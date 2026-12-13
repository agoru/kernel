#!/usr/bin/env bash
# The failing controls of check.sh: each copies this folder, breaks one rule of the gate in the copy, runs the copy's
# check.sh and passes only when the gate fails with the expected line. A control that the gate lets through is a hole.
#   lean/controls.sh [WORK]
# Each control rebuilds the whole tree.
set -uo pipefail
D=$(cd "$(dirname "$0")" && pwd)
W=$(mkdir -p "${1:-/tmp/kernel-lean-controls}" && cd "${1:-/tmp/kernel-lean-controls}" && pwd)
bad=0
control() {  # name, expected FAIL line (a grep -E pattern), python that edits the copy (cwd = the copy)
  local name=$1 want=$2 edit=$3 c="$W/$1"
  rm -rf "$c"; mkdir -p "$c"; cp -r "$D/." "$c/tree"
  (cd "$c/tree" && python3 -I -c "$edit") || { bad=1; echo "FAIL control $name: the edit did not apply"; return; }
  bash "$c/tree/check.sh" "$c/work" > "$c/out.txt" 2>&1; local rc=$?
  if [ "$rc" -ne 0 ] && grep -qE "$want" "$c/out.txt"; then echo "caught   $name"
  else bad=1; echo "MISSED   $name (exit $rc)"; tail -3 "$c/out.txt"; fi
}
control init-in-letters 'FAIL letters/Centre3: imports Init' '
p = "letters/Centre3.lean"; t = open(p).read()
assert t.startswith("module\n\nprelude\npublic import Letters3\n")
t = t.replace("prelude\npublic import Letters3\n", "prelude\npublic import Init\npublic import Letters3\n", 1)
t += "\ntheorem mut_nat : (2 : Nat) + 2 = 4 := rfl\n#print axioms mut_nat\n"
open(p, "w").write(t)'
control init-in-ternary 'FAIL ternary/Tri3: imports Init' '
p = "ternary/Tri3.lean"; t = open(p).read()
assert t.startswith("module\n\nprelude\n")
t = t.replace("module\n\nprelude\n", "module\n\nprelude\npublic import Init\n", 1)
t += "\ntheorem mut_nat : (2 : Nat) + 2 = 4 := rfl\n#print axioms mut_nat\n"
open(p, "w").write(t)'
control init-in-steps 'FAIL steps/NF3Steps: imports Init' '
p = "steps/NF3Steps.lean"; t = open(p).read()
assert t.startswith("module\n\nprelude\npublic import NF3\n")
t = t.replace("prelude\npublic import NF3\n", "prelude\npublic import Init\npublic import NF3\n", 1)
t += "\ntheorem mut_nat : (2 : Nat) + 2 = 4 := rfl\n#print axioms mut_nat\n"
open(p, "w").write(t)'
control attribute-unprinted 'FAIL bridge/Central3: 1 theorems not printed' '
p = "bridge/Central3.lean"; t = open(p).read()
t += "\n@[simp] theorem mut_attr : True := trivial\n"
open(p, "w").write(t)'
control indented-unprinted 'FAIL letters/Turn3: 1 theorems not printed' '
p = "letters/Turn3.lean"; t = open(p).read()
t = t.replace("end Centre", "  theorem mut_ind (w : Word) : ETie w w := erefl w\n\nend Centre", 1)
assert "mut_ind" in t
open(p, "w").write(t)'
control steps-unprinted 'FAIL steps/Move3Steps: 1 theorems not printed' '
p = "steps/Move3Steps.lean"; t = open(p).read()
t += "\ntheorem mut_unp : True := trivial\n"
open(p, "w").write(t)'
control audit-commented 'FAIL the modules audited are not the files of bridge/' '
p = "axioms/AuditBridge.lean"; t = open(p).read()
i = t.index("#auditBridge ")
t = t[:i] + "/-\n" + t[i:] + "\n-/\n"
open(p, "w").write(t)'
control steps-audit-commented 'FAIL the modules audited are not the files of ternary/, letters/ and steps/' '
p = "axioms/Audit.lean"; t = open(p).read()
i = t.index("#audit NF3Steps ")
t = t[:i] + "/-\n" + t[i:] + "\n-/\n"
open(p, "w").write(t)'
control marker-outside-header 'FAIL bridge/OddPart: a bridge file starts with prelude, or its header does not say it is a bridge' '
p = "bridge/OddPart.lean"; t = open(p).read()
assert t.count("**A bridge**") == 1
t = t.replace("**A bridge**", "A bridge", 1) + "\n-- **A bridge**\n"
open(p, "w").write(t)'
control kernel-reads-steps 'FAIL ternary/Pairs3: imports NF3Steps, which is not a file of ternary/' '
p = "ternary/Pairs3.lean"; t = open(p).read()
assert t.startswith("module\n\nprelude\npublic import NF3\n")
t = t.replace("prelude\npublic import NF3\n", "prelude\npublic import NF3Steps\n", 1)
open(p, "w").write(t)'
control core-onestep 'FAIL core Letters3: Centre.mut_orbit_step rests on ONESTEP' '
p = "letters/Letters3.lean"; t = open(p).read()
i = t.rindex("end Centre")
t = t[:i] + ("def MutOrbit (p q P : Word) : Prop := ∀ (Q : Word → Prop), Q q → (∀ (x : Word), Q x → Q (Word.tri x p q)) → Q P\n\n"
  "theorem mut_orbit_step {p q P : Word} (h : MutOrbit p q P) : MutOrbit p q (Word.tri P p q) := fun Q b s => s P (h Q b s)\n\n") + t[i:]
t += "#print axioms Centre.mut_orbit_step\n"
open(p, "w").write(t)'
control core-carrier 'FAIL core Tri3: Tristar3.mut_maps rests on CARRIER,MAPS' '
p = "ternary/Tri3.lean"; t = open(p).read()
i = t.rindex("end Tristar3")
t = t[:i] + "theorem mut_maps {W : Type} (x : W → W) (R : W → W → Prop) (w : W) (h : R (x w) (x w)) : R (x w) (x w) := h\n#print axioms mut_maps\n\n" + t[i:]
open(p, "w").write(t)'
control core-empty 'FAIL core Letters3: Centre.mut_none rests on EMPTY' '
p = "letters/Letters3.lean"; t = open(p).read()
i = t.rindex("end Centre")
t = t[:i] + ("def MutNone : Prop := ∀ (P : Prop), P\n\n"
  "theorem mut_none (w : Word) (h : MutNone) : ETie w w := h (ETie w w)\n\n") + t[i:]
t += "#print axioms Centre.mut_none\n"
open(p, "w").write(t)'
control core-commented 'FAIL the modules read by the core gate are not the files of ternary/ and letters/' '
p = "axioms/Core.lean"; t = open(p).read()
i = t.index("#deep ")
t = t[:i] + "#deep Tri3\n/-\n" + t[i:] + "\n-/\n"
open(p, "w").write(t)'
control cr-hides-import 'FAIL ternary/Twelve3: Lean reads the import Init, which is not a file of ternary/' '
p = "ternary/Twelve3.lean"; t = open(p).read()
assert t.startswith("module\n\nprelude\npublic import Cube3\n")
t = t.replace("prelude\npublic import Cube3\n", "prelude\npublic import Cube3\n--\r/-\npublic import Init\n--\r-/\n", 1)
i = t.rindex("end Tristar3")
t = t[:i] + "theorem mut_bool : Bool.true = Bool.true := rfl\n#print axioms mut_bool\n\n" + t[i:]
open(p, "w", newline="").write(t)'
control cr-refused 'FAIL ternary/Cube3: the scan of the text failed: a carriage return' '
p = "ternary/Cube3.lean"; t = open(p).read()
t = t.replace("\nend Tristar3", "\n-- a line comment\r with a carriage return\nend Tristar3", 1)
assert "\r" in t
open(p, "w", newline="").write(t)'
control string-hides-inductive 'FAIL letters/Shell4: Centre.Two is an inductive type' '
p = "letters/Shell4.lean"; t = open(p).read()
i = t.rindex("end Centre")
t = t[:i] + "set_option trace.profiler.output \"/-\"\ninductive Two : Type\n  | a : Two\n  | b : Two\nset_option trace.profiler.output \"-/\"\n\n" + t[i:]
open(p, "w").write(t)'
control bad-byte-fails-closed 'FAIL steps/Move3Steps: the scan of the text failed: not UTF-8' '
p = "steps/Move3Steps.lean"; t = open(p, "rb").read()
h = b"module\n\nprelude\npublic import Move3\npublic import NF3Steps\n"
assert t.startswith(h)
t = t.replace(h, h + b"-- \xff\npublic import Init\n", 1)
i = t.rindex(b"end Tristar3")
t = t[:i] + b"theorem mut_nat : (2 : Nat) + 2 = 4 := rfl\n#print axioms mut_nat\n\n" + t[i:]
open(p, "wb").write(t)'
control church-form-missed 'NOT NEUTRAL: the Church form of the word is not found exactly 1 times in ternary/Tri3' '
p = "ternary/Tri3.lean"; t = open(p).read()
assert t.count("\nnoncomputable def Word.tri ") == 1
t = t.replace("\nnoncomputable def Word.tri ", "\nprotected noncomputable def Word.tri ", 1)
i = t.rindex("end Tristar3")
t = t[:i] + "noncomputable def Word.one (u : Word) : Word := fun X p _ _ t => u X p p p t\n\n" + t[i:]
open(p, "w").write(t)'
control def-proof 'FAIL letters/Letters3: Centre.mut_proof is a definition whose type is a proposition' '
p = "letters/Letters3.lean"; t = open(p).read()
i = t.rindex("end Centre")
t = t[:i] + "set_option linter.defProp false in\ndef mut_proof (w : Word) : ETie w w := erefl w\n\n" + t[i:]
open(p, "w").write(t)'
control church-unfolded 'NOT NEUTRAL: mut_unfold' '
p = "ternary/Tri3.lean"; t = open(p).read()
i = t.rindex("end Tristar3")
t = t[:i] + "theorem mut_unfold (R : Word → Word → Prop) (h : R Word.A Word.A) : R (fun _ a _ _ _ => a) Word.A := h\n#print axioms mut_unfold\n\n" + t[i:]
open(p, "w").write(t)'
control fold-in-kernel 'NOT NEUTRAL: .*Word.one' '
p = "ternary/Tri3.lean"; t = open(p).read()
i = t.rindex("end Tristar3")
t = t[:i] + "noncomputable def Word.one (u : Word) : Word := fun X p _ _ t => u X p p p t\n\n" + t[i:]
open(p, "w").write(t)'
control module-missing 'FAIL letters/Return3: the first line is not module' '
p = "letters/Return3.lean"; t = open(p).read()
assert t.startswith("module\n\nprelude\n")
t = t.replace("module\n\nprelude\n", "prelude\n", 1)
open(p, "w").write(t)'
if [ "$bad" -eq 0 ]; then echo "ALL CONTROLS CAUGHT"; else echo "SOMETHING MISSED"; fi
exit $bad
