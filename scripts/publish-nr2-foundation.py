#!/usr/bin/env python3
"""Build the exact N-r2 native cache with the previously reviewed research runner.

Release bootstrap only: the source and old runner are pinned independently of later
implementation edits. It publishes no protected data and changes no native sources.
"""
import hashlib, importlib.util, json, os, shutil, subprocess, sys
from pathlib import Path

BASE='eaab711fc7f79a24ea7d045a6d6558f32a4d915d'
repo=Path(__file__).resolve().parents[1]
home=Path(os.environ['CASCADE_HOME']).resolve()
out=Path(os.environ['NR2_RELEASE_OUT']).resolve();out.mkdir(parents=True,exist_ok=True)
bootstrap=home/'bootstrap-checkout'
subprocess.run(['git','worktree','add','--detach',str(bootstrap),BASE],cwd=repo,check=True)
spec=importlib.util.spec_from_file_location('old_research',bootstrap/'scripts/research-lean.py')
r=importlib.util.module_from_spec(spec);spec.loader.exec_module(r)
source=r.selected_source(bootstrap,'N-r2')
project,env,evidence=r.prepare_foundation(bootstrap,source,home,full=True)
r.recheck_foundation(project,source,env)
runtime=project.parents[2]/'runtime/CascadeRuntime'
program=runtime/'runtime/cascade_runtime.py'
subprocess.run([sys.executable,'-I','-B',str(program),'pack','--project',str(project),'--out',str(out),'--kinds','n-build,closure'],env=env,check=True)
lock=json.loads((runtime/'RUNTIME_LOCK.json').read_text())
new=json.loads((out/'BUNDLE.json').read_text())
old=json.loads((home/'research-bundle/BUNDLE.json').read_text())
for name,artifact in old['artifacts'].items():
    if name not in ('n-build','closure'):
        new['artifacts'][name]=dict(artifact,origin={'repository':'WillWhittakerDHP/Cascade-Development-Environment','tag':'cascade-runtime-1.0.0'})
for name in ('n-build','closure'):
    new['artifacts'][name]['origin']={'repository':'WillWhittakerDHP/Cascade-Development-Environment','tag':'cascade-nr2-foundation-1'}
    lock['artifacts'][name]=new['artifacts'][name]
lock['runtime_version']='1.1.0'
lock['note']='N-r2 source profile; artifact bytes freshly built from the exact adopted source by pinned bootstrap.'
lock_path=out/'N-r2.json';lock_path.write_text(json.dumps(lock,indent=1)+'\n')
new['runtime']='CascadeRuntime-1.1.0'
new['foundation']='N-r2'
new['runtime_lock_sha256']=r.digest(lock_path)
# This inventory is derived from actual packaged closure files, not inferred from imports.
# Store complete compiled module names for the planner to check import coverage.
import tarfile
cl=new['artifacts']['closure']
parts=cl.get('parts') or [cl['file']]
archive=out/'closure-whole.tmp'
if len(parts)==1: archive=out/parts[0]
else:
    with archive.open('wb') as dst:
        for part in parts:
            with (out/part).open('rb') as src:shutil.copyfileobj(src,dst)
with tarfile.open(archive,'r:*') as tar:
    modules=sorted({name.split('/lib/lean/',1)[1][:-6].replace('/','.') for name in tar.getnames() if '/lib/lean/' in name and name.endswith('.olean')})
if len(parts)>1:archive.unlink()
new['profiles']={'minimal':{'compiled_modules':modules,'complete_inventory':True,'kind':'native dependency closure'},'full':{'kind':'pinned Mathlib cache'}}
(out/'BUNDLE.json').write_text(json.dumps(new,indent=1)+'\n')
# Record source and exact outputs without pretending cache restore is fresh proof replay.
receipt={'source':source,'generating_base':BASE,'generating_commit':os.environ.get('GITHUB_SHA'),
         'foundation_verification':evidence,'bundle_sha256':r.digest(out/'BUNDLE.json'),
         'runtime_lock_sha256':r.digest(lock_path),'artifacts':new['artifacts'],'closure_modules':len(modules)}
(out/'FOUNDATION_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({'bundle_sha256':receipt['bundle_sha256'],'runtime_lock_sha256':receipt['runtime_lock_sha256'],'build_key':source['build_key'],'closure_modules':len(modules)}))
