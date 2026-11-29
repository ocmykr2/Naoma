const test=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs/promises');
const path=require('node:path');
const {checkLeanStructure,explainLeanStructure,generateLeanReading}=require('./lean-reading.cjs');

const quote='The two groups jointly contain at least five jobs.';
const input={units:[{step:1,page:4,title:'A counting contradiction',text:quote+' Two machines can hold at most four of them.'}],context:{
  title:'A capacity bound',scope:'step',step:1,history:[],stepSkills:[],question:'Why do the jobs not fit?',
  stage:{partId:'count',title:'Compare demand and capacity',sourceSteps:[1],opening:'Count the distinct jobs.',
    localPrerequisites:[{id:'capacity',kind:'lemma',originPartId:'packing',title:'Packing limit',meaning:'Each machine fits two jobs.'}]}}};
const open={id:'count-jobs',title:'Count the jobs',claim:quote,assumptions:[],dependsOn:[],priorPartIds:[],sourceStep:1,sourceQuote:quote,
  scope:'The two groups are taken from the schedule.',formal:null};
const close={id:'compare',title:'Compare with capacity',claim:'Five jobs exceed four available places.',
  assumptions:['The counts apply to the same jobs.'],dependsOn:['count-jobs'],priorPartIds:['packing'],sourceStep:1,
  sourceQuote:'Two machines can hold at most four of them.',scope:'The numerical comparison uses the demand and capacity established above.',
  formal:{variables:[],hypotheses:[],conclusion:'(5 : Nat) > 4',tactic:'decide'}};
const structure={goal:'Find where the five jobs would go.',modules:[open,close]};
const explanations={overview:'The proof counts the jobs, then bounds the places they could occupy.',
  modules:[{id:open.id,explanation:'The two groups force five distinct jobs into the schedule.',modelingIssue:''},
    {id:close.id,explanation:'With four places available, even the fifth job already exceeds the capacity.',modelingIssue:''}]};
const unproved={status:'unproved',version:'fixture',source:'arithmetic goal',detail:'unsolved goal',axioms:[]};

// Reuse the paired paper/check fixtures in the repair and validation cases.
// Deliver each half through the same separate worker schemas used in production.
function generateFixture(input,options) {
  const worker=options.worker;
  let checks=[];
  return generateLeanReading(input,{...options,worker:async request=>{
    const phase=path.basename(request.outputPath,'.json');
    if (phase==='local-checks') return fs.writeFile(request.outputPath,JSON.stringify({checks}));
    await worker(request);
    if (phase!=='formulation') return;
    let draft;
    try { draft=JSON.parse(await fs.readFile(request.outputPath,'utf8')); } catch { return; }
    if (!Array.isArray(draft?.modules)) return;
    checks=draft.modules.filter(row=>row.formal).map(({id,scope,formal})=>({id,scope,formal}));
    draft.modules=draft.modules.map(({scope,formal,...row})=>({...row,kind:formal?'calculation':'other'}));
    await fs.writeFile(request.outputPath,JSON.stringify(draft));
  }});
}

test('only the paper pass can define steps, premises and dependencies, even when the checker introduces helpers',async()=>{
  const sentence='Lemma 1. Removing two counters from a pile of five leaves three counters.';
  const paper={...input,units:[{...input.units[0],text:sentence}]};
  const sourceRow={...open,id:'remaining',kind:'calculation',title:'Count the remaining counters',
    claim:sentence,sourceQuote:sentence};
  const helper='Invented coercion lemma',projection={variables:[],hypotheses:[],conclusion:'(5 : Nat) - 2 = 3',tactic:'decide'};
  const phases=[];
  const guide=await generateLeanReading(paper,{verify:async formal=>{
    phases.push('verify');assert.deepEqual(formal,projection);
    return {status:'verified',source:helper,detail:'Extra tactic prerequisite'};
  },worker:async({outputPath,schemaPath,prompt})=>{
    const phase=path.basename(outputPath,'.json');phases.push(phase);
    const schema=JSON.parse(await fs.readFile(schemaPath,'utf8'));
    let response;
    if (phase==='formulation') {
      const fields=schema.properties.modules.items.properties;
      assert.equal(fields.formal,undefined);assert.equal(fields.scope,undefined);
      assert.doesNotMatch(prompt,/bounded formulation language|Lean 4|proof strategy/u);
      response={goal:'Count the remaining counters.',modules:[sourceRow]};
    } else if (phase==='local-checks') {
      assert.deepEqual(Object.keys(schema.properties.checks.items.properties),['id','scope','formal']);
      response={goal:helper,checks:[
        {id:'coercion',scope:helper,formal:projection},
        {id:'remaining',title:helper,claim:helper,dependsOn:['coercion'],assumptions:[helper],scope:helper,formal:projection}]};
    } else {
      assert.equal(phase,'explanation');
      assert.match(prompt,/"checkedCalculation"/u);
      assert.ok(prompt.includes(sentence));
      assert.ok(!prompt.includes(helper));assert.ok(!prompt.includes('Extra tactic prerequisite'));
      response={overview:'The paper counts what remains after the removal.',
        modules:[{id:'remaining',explanation:'Three counters remain in the pile.',modelingIssue:''}]};
    }
    await fs.writeFile(outputPath,JSON.stringify(response));
  }});
  assert.deepEqual(phases,['formulation','local-checks','verify','explanation']);
  assert.deepEqual(guide.modules.map(({id,title,claim,assumptions,dependsOn,sourceQuote})=>
    ({id,title,claim,assumptions,dependsOn,sourceQuote})),[
    {id:'remaining',title:sourceRow.title,claim:sentence,assumptions:[],dependsOn:[],sourceQuote:sentence}]);
});

test('a definition needs no formalization call and an unusable private projection preserves a paper inference',async()=>{
  for (const kind of ['definition','logical inference']) {
    const phases=[];
    const guide=await generateLeanReading(input,{verify:()=>assert.fail('No usable local calculation.'),worker:async({outputPath,prompt})=>{
      const phase=path.basename(outputPath,'.json');phases.push(phase);
      if (phase==='local-checks') return fs.writeFile(outputPath,'{');
      if (phase==='explanation') assert.doesNotMatch(prompt,/checkedCalculation|unsolved goal/u);
      const response=phase==='formulation'?{goal:structure.goal,modules:[{...open,kind}]}:
        {...explanations,modules:[explanations.modules[0]]};
      await fs.writeFile(outputPath,JSON.stringify(response));
    }});
    assert.deepEqual(phases,['formulation',...(kind==='definition'?[]:['local-checks']),'explanation']);
    assert.deepEqual(guide.modules.map(m=>m.id),[open.id]);
    assert.equal(guide.modules[0].sourceQuote,quote);
  }
});

test('a saved paper outline survives an interrupted private check and a later checker outage',async()=>{
  let saved;
  const phases=[];
  const resume=()=>generateLeanReading(input,{loadDraft:async()=>structuredClone(saved),saveDraft:async draft=>{saved=structuredClone(draft);},
    worker:async({outputPath,retryTransient,timeoutMs})=>{
      const phase=path.basename(outputPath,'.json');phases.push(phase);
      if (phase==='local-checks') {
        assert.equal(retryTransient,false);assert.ok(timeoutMs<=90000);
        if (phases.length===2) throw Object.assign(Error('Sign in'),{workerCode:'login'});
        throw Object.assign(Error('Temporary loss of connection'),{workerCode:'network'});
      }
      const response=phase==='formulation'?{goal:structure.goal,modules:[{...open,kind:'logical inference'}]}:
        {...explanations,modules:[explanations.modules[0]]};
      await fs.writeFile(outputPath,JSON.stringify(response));
    }});
  await assert.rejects(resume(),{workerCode:'login'});
  assert.equal(saved.pendingLocalChecks,true);
  const guide=await resume();
  assert.deepEqual(phases,['formulation','local-checks','local-checks','explanation']);
  assert.equal(guide.modules[0].sourceQuote,quote);assert.equal(saved.pendingLocalChecks,false);
});

test('an empty worker result during formulation retries before checking the real proposition',async()=>{
  const calls=[];
  const guide=await generateFixture(input,{verify:async p=>{calls.push('verify');assert.deepEqual(p,close.formal);return unproved;},
    worker:async({schemaPath,outputPath,requireOutput})=>{
      assert.ok(requireOutput);
      const phase=path.basename(schemaPath).split('-')[0];calls.push(phase);
      if (calls.length===1) return;
      await fs.writeFile(outputPath,JSON.stringify(phase==='formulation'?structure:explanations));
    }});
  assert.deepEqual(calls,['formulation','formulation','verify','explanation']);
  assert.equal(guide.modules[1].verification.status,'unproved');
});

test('an unsuccessful private check leaves only the source steps with the writer and preserves dependencies',async()=>{
  const sequence=[];
  const out=await generateFixture(input,{
    verify:async p=>{sequence.push('checker');assert.deepEqual(p,close.formal);return unproved;},
    worker:async ({prompt,schemaPath,outputPath,webSearch})=>{
      assert.equal(webSearch,false);assert.ok(prompt.includes(quote));
      const phase=path.basename(schemaPath).split('-')[0];sequence.push(phase);
      if(phase==='formulation')await fs.writeFile(outputPath,JSON.stringify({...structure,modules:[open,{...close,verification:{status:'verified'}}]}));
      else {
        assert.doesNotMatch(prompt,/"status":"(?:verified|unproved|unformalized)"|unsolved goal|arithmetic goal|checkedCalculation/u);
        await fs.writeFile(outputPath,JSON.stringify(explanations));
      }
    }});
  assert.deepEqual(sequence,['formulation','checker','explanation']);
  assert.equal(out.modules[1].verification.status,'unproved');
  assert.equal(out.modules[1].sourcePage,4);
  assert.deepEqual(out.modules[1].dependsOn,[open.id]);assert.deepEqual(out.modules[1].priorPartIds,['packing']);
  assert.equal(out.modules[1].explanation,explanations.modules[1].explanation);
});

test('validation rejects crossed source steps, circular dependencies, arbitrary origins, and hidden assumptions before checking',async()=>{
  const unexpected=()=>assert.fail('Verifier must not see an invalid graph.');
  for(const change of [{sourceStep:2},{sourceQuote:'A sentence from another paper.'},{id:open.id},{dependsOn:[close.id]},
    {priorPartIds:['unrelated-section']},{sourceQuote:''},{assumptions:[],formal:{...close.formal,hypotheses:[{name:'fits',expression:'True'}]}},
    {claim:'The Lean kernel verified this inequality.'}]){
    await assert.rejects(()=>checkLeanStructure(input,{...structure,modules:[open,{...close,...change}]},{verify:unexpected}));
  }
  const scanned={...input,units:[{...input.units[0],text:''}]};
  const checked=await checkLeanStructure(scanned,{goal:structure.goal,modules:[{...open,sourceQuote:''}]},{visualSteps:[1],verify:unexpected});
  assert.equal(checked.modules[0].sourcePage,4);
});

test('a source-correspondence mismatch cannot publish a formally checked claim as support for the paper',async()=>{
  const checked=await checkLeanStructure(input,structure,{verify:async()=>({...unproved,status:'verified'})});
  assert.throws(()=>explainLeanStructure(checked,{...explanations,modules:[explanations.modules[0],
    {...explanations.modules[1],modelingIssue:'The selected instance uses a stronger load bound.'}]}),/disagrees with the paper/);
  assert.equal(checked.modules[1].verification.status,'verified');
  assert.throws(()=>explainLeanStructure(checked,{...explanations,overview:'The proof assistant verified this.'}));
  assert.throws(()=>explainLeanStructure(checked,{...explanations,modules:explanations.modules.toReversed()}));
});

test('a section quotation is recovered from the assigned passage before another formulation is requested',async()=>{
  const original='The twig length \\(d_i\\) is at most two.';
  const proposal='The twig  length \\(d_{i}\\) is at most two.';
  const twigInput={...input,units:[{...input.units[0],text:original}]};
  const twigStructure={goal:'Measure the twig.',modules:[{...open,sourceQuote:proposal}]};
  const calls=[];
  const result=await generateFixture(twigInput,{worker:async({schemaPath,outputPath})=>{
    const phase=path.basename(schemaPath).split('-')[0];calls.push(phase);
    const value=phase==='formulation'?twigStructure:{...explanations,modules:[explanations.modules[0]]};
    await fs.writeFile(outputPath,JSON.stringify(value));
  }});
  assert.deepEqual(calls,['formulation','explanation']);
  assert.equal(result.modules[0].sourceQuote,original);
  for(const [text,sourceQuote] of [[original,proposal.replace('{i}','{j}')],[original+' '+original,proposal]]){
    await assert.rejects(checkLeanStructure({...twigInput,units:[{...twigInput.units[0],text}]},
      {...twigStructure,modules:[{...open,sourceQuote}]},{}),{workerCode:'locator'});
  }
});

test('a legacy reading guide cannot supply a paper step or appear as an original source anchor',async()=>{
  const note='The auxiliary lantern lemma needs a parity assumption.';
  const paper={...input,context:{...input.context,stage:{...input.context.stage,sourceAnchors:[{step:1,phrase:note}]}},
    units:[{...input.units[0],text:'Original manuscript page 4\r\n\r\n'+quote+'\r\n\r\nReading guide for this step\r\n\r\n'+note}]};
  const wrong={goal:structure.goal,modules:[{...open,sourceQuote:note}]};
  await assert.rejects(checkLeanStructure(paper,wrong),{workerCode:'locator'});
  const guide=await generateLeanReading(paper,{worker:async({directory,prompt,outputPath})=>{
    const evidence=JSON.parse(await fs.readFile(path.join(directory,'source.json'),'utf8'));
    assert.equal(evidence[0].text,quote);assert.ok(!prompt.includes(note));
    const value=path.basename(outputPath)==='formulation.json'?{goal:structure.goal,modules:[{...open,kind:'statement'}]}:
      {...explanations,modules:[explanations.modules[0]]};
    await fs.writeFile(outputPath,JSON.stringify(value));
  }});
  assert.equal(guide.modules[0].sourceQuote,quote);
});

test('a checked but misrepresented claim and its dependent step are rebuilt from the original passage before publication',async()=>{
  for(const persistentMismatch of [false,true]){
    const conclusions=[], review=[];
    let proposals=0;
    const pending=generateFixture(input,{
      verify:async p=>{conclusions.push(p.conclusion);return {...unproved,status:'verified'};},
      worker:async({schemaPath,prompt,outputPath})=>{
        const phase=path.basename(schemaPath).split('-')[0];
        if(phase==='formulation'){
          proposals++;
          if (proposals>1) assert.ok(prompt.includes('stronger bound than the source'));
          const claim=proposals===1?'Every input has exactly five jobs.':open.claim;
          const formal=proposals===1?{...close.formal,conclusion:'5 = 5'}:close.formal;
          await fs.writeFile(outputPath,JSON.stringify({...structure,modules:[{...open,claim},{...close,formal}]}));
        }else{
          review.push(phase);
          const issue=proposals===1 || persistentMismatch?'A stronger bound than the source is assumed.':'';
          await fs.writeFile(outputPath,JSON.stringify({...explanations,modules:[
            {...explanations.modules[0],modelingIssue:issue},explanations.modules[1]]}));
        }
      }
    });
    if(persistentMismatch)await assert.rejects(pending,/disagrees with the paper/);
    else{
      const published=await pending;
      assert.equal(published.modules[0].claim,open.claim);
      assert.equal(published.modules[1].formal.conclusion,close.formal.conclusion);
    }
    assert.deepEqual(conclusions,['5 = 5',close.formal.conclusion]);assert.equal(review.length,2);
  }
});

test('a bad source quotation is repaired before the proposition is checked; a writer repair never reruns the checker',async()=>{
  const counts={formulation:0,explanation:0,check:0};
  await generateFixture(input,{
    verify:async()=>{counts.check++;return unproved;},
    worker:async ({schemaPath,outputPath})=>{
      const phase=path.basename(schemaPath).split('-')[0];counts[phase]++;
      const draft=phase==='formulation'?
        (counts.formulation===1?{...structure,modules:[{...open,sourceQuote:'Fabricated quotation.'},close]}:structure):
        (counts.explanation===1?{...explanations,overview:'Lean verified the argument.'}:{text:explanations.overview,modelingIssue:''});
      await fs.writeFile(outputPath,JSON.stringify(draft));
    }});
  assert.deepEqual(counts,{formulation:2,explanation:2,check:1});
});

test('private field diagnostics distinguish length, malformed math, process terms and invisible characters',async()=>{
  const checked=await checkLeanStructure(input,structure,{verify:async()=>unproved});
  for(const [value,issue,detail] of [
    [' ','empty','nonempty'],['a'.repeat(3201),'length','3201'],
    ['There are \\(x jobs.','math-delimiter','unmatched'],
    ['The \\(x\x0b\\ge 1\\) jobs remain.','control','U+000B'],
    ['The \\(\\href{x}{y}\\) jobs remain.','unsupported-tex','href'],
    ['The \\(\\) jobs remain.','malformed-formula','empty'],
    ['The **remaining jobs** fit.','markdown','Markdown'],
    ['The <b>jobs</b> fit.','html','HTML'],
    ['The proof assistant completed this.','internal-language','proof assistant']
  ]){
    assert.throws(()=>explainLeanStructure(checked,{...explanations,modules:[explanations.modules[0],
      {...explanations.modules[1],explanation:value}]}),e=>
      e.workerCode==='format' && e.issue===issue && e.message.includes(detail) &&
      e.message.includes('modules[1].explanation') && e.message.includes(close.id));
  }
});

test('field repair edits only the offending explanation, preserves siblings and stops on repeated failure',async()=>{
  for(const recover of [true,false]) {
    const calls=[];
    const broken=String.raw`There are \ge four places.`;
    const pending=generateFixture(input,{verify:async()=>{calls.push('verify');return unproved;},
      worker:async({outputPath,prompt})=>{
        const phase=path.basename(outputPath,'.json');calls.push(phase);
        let reply;
        if(phase==='formulation') reply=structure;
        else if(phase==='explanation') reply={...explanations,modules:[explanations.modules[0],{...explanations.modules[1],explanation:broken}]};
        else {
          assert.equal(phase,'explanation-field');
          for(const term of ['modules[1].explanation','\\\\ge',close.id,'Private field diagnostic',quote]) assert.ok(prompt.includes(term),term);
          reply={text:recover?explanations.modules[1].explanation:broken,modelingIssue:''};
        }
        await fs.writeFile(outputPath,JSON.stringify(reply));
      }});
    if(recover) {
      const guide=await pending;
      assert.deepEqual(guide.modules.map(row=>row.explanation),explanations.modules.map(row=>row.explanation));
    } else await assert.rejects(pending,e=>e.workerCode==='format' && e.issue==='math-delimiter');
    assert.deepEqual(calls,['formulation','verify','explanation','explanation-field',...recover?[]:['explanation-field']]);
  }
});

test('a saved raw formulation is validated and checked again; a source mismatch clears it',async()=>{
  for(const invalidSource of [false,true]){
    const calls=[],saves=[];
    await generateFixture(input,{
      loadDraft:async()=>({...structure,modules:[{...open,sourceQuote:invalidSource?'quotation from another source':quote},close]}),
      saveDraft:async draft=>saves.push(structuredClone(draft)),verify:async()=>{calls.push('verify');return unproved;},
      worker:async({outputPath})=>{
        const phase=path.basename(outputPath,'.json');calls.push(phase);
        await fs.writeFile(outputPath,JSON.stringify(phase==='formulation'?structure:explanations));
      }});
    assert.deepEqual(calls,[...invalidSource?['formulation']:[],'verify','explanation']);
    if (invalidSource) {
      assert.equal(saves.length,3);assert.equal(saves[0],null);
      assert.equal(saves[1].pendingLocalChecks,true);assert.equal(saves[1].modules[1].formal,null);
      assert.equal(saves[2].pendingLocalChecks,false);assert.deepEqual(saves[2].modules[1].formal,close.formal);
      assert.deepEqual(saves[2].modules.map(m=>m.sourceQuote),structure.modules.map(m=>m.sourceQuote));
    } else assert.deepEqual(saves,[structure]);
  }
});

test('the structured reading uses adapted symbols in both writing passes and exact original symbols in its source passage',async()=>{
  const {notationRevision}=require('./notation-adaptation.cjs');
  const source='The combined demand N is at least five jobs. The two machines can hold four.';
  const sourceQuote='The combined demand N is at least five jobs.';
  const notationEdition={revision:notationRevision,referenceTitle:'A queueing convention',
    mappings:[{concept:'combined job demand',original:'N',preferred:'Q',partIds:['count'],sourceStep:1,sourceQuote,
      referenceStep:1,referenceQuote:'Q is the combined job demand.'}],
    parts:[{id:'count',title:'Bound the combined demand',reading:'Compare the demand \\(Q\\) with four places.',sourceStep:1,sourceQuote}],
    overview:{paragraphs:['Five jobs need room.','Only four places are available.'],suggestions:[{question:'How large is the demand?',step:1}]}};
  const paper={context:{...input.context,notationEdition},units:[{...input.units[0],text:source}]};
  const phrase='The demand \\(Q\\) exceeds the four available places.';
  const row={...open,claim:phrase,assumptions:['There are at least five jobs.'],sourceQuote,scope:'Count jobs.',formal:close.formal};
  const stages=[];
  const guide=await generateFixture(paper,{
    verify:async proposition=>{stages.push('check');assert.deepEqual(proposition,close.formal);return unproved;},
    worker:async({prompt,schemaPath,outputPath})=>{
      const phase=path.basename(schemaPath).split('-')[0];
      stages.push(phase);
      assert.ok(prompt.includes(notationEdition.referenceTitle));
      assert.ok(prompt.includes(sourceQuote));
      const first=stages.filter(s=>s===phase).length===1;
      const spelling=first?'The demand \\(N\\) exceeds the four available places.':phrase;
      await fs.writeFile(outputPath,JSON.stringify(phase==='formulation'?{goal:'Compare the demand with capacity.',modules:[{...row,claim:spelling}]}:
        {overview:'Count the available places.',modules:[{id:row.id,explanation:spelling,modelingIssue:''}]}));
    }
  });
  assert.deepEqual(stages,['formulation','formulation','check','explanation','explanation']);
  assert.equal(guide.modules[0].claim,phrase);
  assert.equal(guide.modules[0].sourceQuote,sourceQuote);
});
