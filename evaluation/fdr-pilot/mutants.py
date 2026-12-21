import csv,json,os,sys,shutil
from concurrent.futures import ProcessPoolExecutor
from run_pilot import run,ANN,LABELS,WORK
import tla_dump as td
from project import project,Canon
def todo():
    T={}
    for r in csv.DictReader(open(LABELS)):
        if r['spec'] in ANN and int(r['new'])>0 and r['label']!='UNCLEAR':
            T.setdefault(r['spec'],[]).append(r)
    return T
def do_spec(args):
    spec,rows=args
    out_f=f'results/{spec}.json'
    if os.path.exists(out_f): return spec,'cached'
    C=Canon(spec); pats=ANN[spec]
    O_raw=set(); O_proj=set()
    for s in td.states(f'{WORK}/{spec}/orig/st.dump'):
        O_raw.add(s); O_proj.add(C.key(project(s,pats)))
    res=[]
    for r in rows:
        key=f"{r['op']}|{r['line']}|{r['idx']}"; tag=f"m{r['line']}_{r['idx']}"
        x=run(spec,tag,key)
        rec=dict(spec=spec,op=r['op'],line=r['line'],idx=r['idx'],label=r['label'],e10_mut=int(r['mut']),
                 e10_new=int(r['new']),e10_missing=int(r['missing']),outcome=x['outcome'],distinct=x['distinct'])
        if os.path.exists(x['dump']):
            newraw=0; newproj={}
            for s in td.states(x['dump']):
                if s not in O_raw: newraw+=1
                k=C.key(project(s,pats))
                if k not in O_proj: newproj[k]=newproj.get(k,0)+1
            rec.update(raw_new_nosym=newraw,new_outcomes=len(newproj),states_with_new_outcome=sum(newproj.values()),
                       examples=sorted(newproj,key=len)[:3])
        rec['valid']=(rec['outcome']=='SURVIVED' and rec['distinct']==rec['e10_mut'])
        res.append(rec)
        shutil.rmtree(f'{WORK}/{spec}/{tag}',ignore_errors=True)
    json.dump(dict(spec=spec,orig_states=len(O_raw),orig_outcomes=len(O_proj),mutants=res),open(out_f,'w'),indent=1)
    return spec,f'{len(res)} mutants, {sum(m["valid"] for m in res)} valid'
if __name__=='__main__':
    os.makedirs('results',exist_ok=True)
    T=todo(); print('mutants to run:',sum(map(len,T.values())),'specs',len(T),flush=True)
    order=sorted(T.items(),key=lambda kv:-len(kv[1]))
    with ProcessPoolExecutor(4) as ex:
        for spec,msg in ex.map(do_spec,order): print(spec,msg,flush=True)
