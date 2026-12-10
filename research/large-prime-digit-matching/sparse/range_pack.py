"""Emit kernel-checkable rational trees and the digit-set/rule index."""
import ast
import json
import re
from math import prod
from multi import ROOT, term

dest = ROOT / "lean"
data = json.loads((ROOT / "sparse/rational-coarse.json").read_text())
settings = "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"
ns = "namespace RationalSparse.Range\n"
end = "\nend RationalSparse.Range\n"
def save(name, text):
    (dest / (name + ".lean")).write_text(text, encoding="utf8")
def listterm(items):
    return "[" + ",".join(items) + "]"
def allmem(names):
    return "\n".join(f"  refine List.forall_mem_cons.mpr ⟨{a},?_⟩" for a in names) + "\n  simp\n"

# Balance batches by the number of nodes.
groups = [[] for _ in range(8)]
loads = [0]*len(groups)
for i, (_, _, certs) in sorted(enumerate(data), key=lambda z:-z[1][2][0][2]):
    assert len(certs)==1
    g = min(range(len(groups)), key=loads.__getitem__)
    groups[g].append(i)
    loads[g] += certs[0][2]
for group in groups:group.sort()

index = "import Mathlib.Data.Finset.Powerset\n"+settings+ns
for i,(ds,_,cs) in enumerate(data):
    index += f"def rec{i:03} : List Nat × Nat := ({ds},{cs[0][0]})\n"
for g,ids in enumerate(groups):
    index += f"def batch{g} := {listterm([f'rec{i:03}' for i in ids])}\n"
index += "def batches := " + " ++ ".join("batch"+str(i) for i in range(len(groups)))+"\n"
save("RangeIndex", index+end)
for g,ids in enumerate(groups):
    txt = "import RangeIndex\nimport RationalRecords\n"+settings+ns
    for i in ids:
        ds,_,cs = data[i]
        _,t,_ = cs[0]
        txt += f"def tree{i:03} : Tree := {term(t)}\n"
        txt += f"theorem pass{i:03} : Refutes rec{i:03} := from_check rec{i:03} tree{i:03} (by decide +kernel)\n"
    txt += f"theorem passBatch{g} : ∀ b ∈ batch{g}, Refutes b := by\n" + allmem([f'pass{i:03}' for i in ids])
    save("RangeNumbers"+str(g), txt+end)

text=(dest/"ArithmeticNumbers.lean").read_text(encoding="utf8")
facs=[ast.literal_eval(v) for v in re.findall(r"def fs\d+ : [^\n]*? := ([^\n]+)",text)]
assert len(facs)==95
txt="import RatRules\nimport ArithmeticNumbers\n"+settings+ns+"open MatchingArithmetic\n"
for i,fs in enumerate(facs):
    q=prod(p for p,e in fs if p>3000)
    txt+=f"def rr{i:02} : Rule := ((ds{i:02},ps{i:02}),{q})\n"
    txt+=f"theorem sr{i:02} : RuleOK rr{i:02} := make_rule _ _ fs{i:02} _ (by decide +kernel) num{i:02} (by decide +kernel)\n"
txt += "def rules := "+listterm([f"rr{i:02}" for i in range(95)])+"\n"
txt += "theorem rules_ok : ∀ r ∈ rules, RuleOK r := by\n"+allmem([f"sr{i:02}" for i in range(95)])
save("RangeRules",txt+end)
print(len(data),len(facs),loads)
