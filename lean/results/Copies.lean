module

prelude
public import SpineCentre

/-! Copies, roots and contexts. `U` is the word `u` read at the powers `m = 1 + 6 j` of its letters, and `P Q` the laps
between the two. The tie `U ~ [u P Q]` is a chain at each letter (`copy7_*`), goes from `m` to `m + 6` (`copy_up_*`) and
is kept by the act (`copy_act`); the passes it asks for are kept by the act too (`MetaClose`). So at each two written
words of one length `U ~ V` gives `u ~ v` by a derived rule (`copy_back`). The chains with no theorem below are in
`restated/RestatedCopies.lean`. -/

@[expose] public section

namespace Tristar3
namespace Reproof
namespace Copies

variable {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
  (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
  (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
  (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
  (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
  (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
  (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
  (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))

include carry pullF pullB meet nest in
/-- at x, from m to m + 6 -/
theorem copy_up_T {A P Q : Word} (h : K A (tri T P Q)) :
    K (tri T T (tri T T (tri T T A))) (tri T (tri T T (tri T T (tri T T P))) Q) :=
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (pullB T T (tri T T (tri T T (tri T T A))) (tri T T (tri T T (tri T T (tri T P Q)))) (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T h))))) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T P Q))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T (tri T T P) Q))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T (tri T T (tri T T P)) Q))))

include carry pullF pullB meet nest eBTF eFTB eBFT eFBT in
/-- at y, from m to m + 6 -/
theorem copy_up_F {A P Q : Word} (h : K A (tri F P Q)) :
    K (tri F F (tri F F (tri F F A))) (tri F (tri T T (tri T T (tri T T P))) Q) :=
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eBFT) (Base6.exch_of carry pullF pullB meet nest eBTF) (Base6.exch_of carry pullF pullB meet nest eFBT) A) (Base6.trans meet nest pullF (pullB T T (tri T T (tri T T (tri T T A))) (tri T T (tri T T (tri T T (tri F P Q)))) (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T h))))) (Base6.symm meet nest pullF (Spine.Centre.pass carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eFTB) (Base6.exch_of carry pullF pullB meet nest eBTF) P Q)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T P Q)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T (tri T T P) Q))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T T (tri T T (tri T T P)) Q)))))

include carry pullF pullB meet nest eBTF eFTB eBFT eFBT in
/-- at z, from m to m + 6 -/
theorem copy_up_B {A P Q : Word} (h : K A (tri B P Q)) :
    K (tri B B (tri B B (tri B B A))) (tri B (tri T T (tri T T (tri T T P))) Q) :=
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eFBT) (Base6.exch_of carry pullF pullB meet nest eFTB) (Base6.exch_of carry pullF pullB meet nest eBFT) A) (Base6.trans meet nest pullF (pullB T T (tri T T (tri T T (tri T T A))) (tri T T (tri T T (tri T T (tri B P Q)))) (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T h))))) (Base6.symm meet nest pullF (Spine.Centre.pass carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eBTF) (Base6.exch_of carry pullF pullB meet nest eFTB) P Q)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T P Q)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T (tri T T P) Q))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B T T (tri T T (tri T T P)) Q)))))

include carry pullF pullB meet nest in
/-- the copy of the act of three words is the act, the laps of the three behind it -/
theorem copy_act {u v w U V W P Q M N G H : Word} (hU : K U (tri u P Q)) (hV : K V (tri v M N)) (hW : K W (tri w G H)) (pPv : K (tri P Q v) (tri v P Q)) (pPw : K (tri P Q w) (tri w P Q)) (pMw : K (tri M N w) (tri w M N)) :
    K (tri U V W) (tri (tri u v w) (tri P Q M) (tri N G H)) :=
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (pullB u u (tri U V W) (tri U V (tri w G H)) (Base6.c1_of carry pullF pullB meet nest _ _ u u (Base6.c3_of carry pullF pullB meet nest _ _ U V hW))) (carry _ _ U (tri w G H) (pullB u u V (tri v M N) (Base6.c1_of carry pullF pullB meet nest _ _ u u hV)))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ (tri v M N) (tri w G H) hU) (Base6.trans meet nest pullF (nest u P Q (tri v M N) (tri w G H)) (carry _ _ u (tri w G H) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest P Q v M N)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ u (tri w G H) (Base6.symm meet nest pullF (nest P Q v M N))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest u (tri P Q v) M N (tri w G H)) (carry _ _ u (tri M N (tri w G H)) (pullB u u (tri P Q v) (tri v P Q) (Base6.c1_of carry pullF pullB meet nest _ _ u u pPv))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ u (tri v P Q) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest M N w G H))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ u (tri v P Q) (Base6.symm meet nest pullF (nest M N w G H))) (Base6.c3_of carry pullF pullB meet nest _ _ u (tri v P Q) (Base6.c1_of carry pullF pullB meet nest _ _ G H pMw)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.n23 carry pullF pullB meet nest u v P Q (tri (tri w M N) G H)) (Base6.c3_of carry pullF pullB meet nest _ _ u v (Base6.c3_of carry pullF pullB meet nest _ _ P Q (nest w M N G H)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ u v (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest P Q w (tri M N G) H))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ u v (Base6.symm meet nest pullF (nest P Q w (tri M N G) H))) (Base6.c3_of carry pullF pullB meet nest _ _ u v (Base6.c1_of carry pullF pullB meet nest _ _ (tri M N G) H pPw))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ u v (nest w P Q (tri M N G) H)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest u v w (tri P Q (tri M N G)) H)) (Base6.symm meet nest pullF (nest u v w (tri P Q (tri M N G)) H)))) (Base6.trans meet nest pullF (carry _ _ (tri u v w) H (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest P Q M N G))) (Base6.trans meet nest pullF (carry _ _ (tri u v w) H (Base6.symm meet nest pullF (nest P Q M N G))) (Base6.n23 carry pullF pullB meet nest (tri u v w) (tri P Q M) N G H))))))

include pullF pullB meet nest in
/-- two copies tied, the laps the same, give the two words tied -/
theorem copy_back {u v U V P Q : Word} (hU : K U (tri u P Q)) (hV : K V (tri v P Q)) (h : K U V) :
    K u v :=
  pullB P Q _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF hU) (Base6.trans meet nest pullF h hV))

include carry pullF pullB meet nest in
/-- v^3 ~ w^3 and v^7 ~ w^7 give v ~ w -/
theorem root_3_7 {v w : Word} (hm : K (tri v v v) (tri w w w)) (hn : K (tri v v (tri v v (tri v v v))) (tri w w (tri w w (tri w w w)))) :
    K v w :=
  (pullF w w v w (pullF w w (tri w w v) (tri w w w) (pullF w w (tri w w (tri w w v)) (tri w w (tri w w w)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ w w (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest w w w w v))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ w w (carry _ _ w v (pullB w w (tri w w w) (tri v v v) (Base6.c1_of carry pullF pullB meet nest _ _ w w (Base6.symm meet nest pullF hm))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest w w w (tri v v v) v)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest w w w (tri v v v) v)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ (tri v v v) v (Base6.symm meet nest pullF hm)) (pullB w w (tri (tri v v v) (tri v v v) v) (tri w w (tri w w (tri w w w))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ w w (nest v v v (tri v v v) v)) (Base6.c1_of carry pullF pullB meet nest _ _ w w (Base6.n23 carry pullF pullB meet nest v v v (tri v v v) v))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ w w (Base6.c3_of carry pullF pullB meet nest _ _ v v (Base6.n23 carry pullF pullB meet nest v v v v v))) (Base6.c1_of carry pullF pullB meet nest _ _ w w hn))))))))))

include carry pullF pullB meet nest in
/-- v^5 ~ w^5 and v^7 ~ w^7 give v ~ w -/
theorem root_5_7 {v w : Word} (hm : K (tri v v (tri v v v)) (tri w w (tri w w w))) (hn : K (tri v v (tri v v (tri v v v))) (tri w w (tri w w (tri w w w)))) :
    K v w :=
  (pullF w w v w (pullF w w (tri w w v) (tri w w w) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ w w (Base6.symm meet nest pullF (Spine.Six.flip2BF carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip2FB carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip2BF carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF w w (tri w v v) (tri w w w) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullF w w (tri (tri w w w) v v) (tri w w (tri w w w)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB w w (tri v v (tri v v (tri v v v))) (tri w w (tri w w (tri w w w))) (Base6.symm meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ w w (Base6.symm meet nest pullF hn))))) (Base6.c3_of carry pullF pullB meet nest _ _ v v (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest v v v v v)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ v v (Base6.symm meet nest pullF (nest v v v v v))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest v v (tri v v v) v v)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest v v (tri v v v) v v)) (Base6.c1_of carry pullF pullB meet nest _ _ v v hm)) (Base6.trans
  meet nest pullF (nest w w (tri w w w) v v) (Base6.n23 carry pullF pullB meet nest w w (tri w w w) v v))))))) (Base6.trans meet nest pullF (nest w w w v v) (Base6.n23 carry pullF pullB meet nest w w w v v))))))) w))) w))) v))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip2BF carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip2FB carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip2BF carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF w w (tri w v v) (tri w w w) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullF w w (tri (tri w w w) v v) (tri w w (tri w w w)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB w w (tri v v (tri v v (tri v v v))) (tri w w (tri w w (tri w w w))) (Base6.symm meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ w w (Base6.symm meet nest pullF hn))))) (Base6.c3_of carry pullF pullB meet nest _ _ v v (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest v v v v v)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ v v (Base6.symm meet nest pullF (nest v v v v v))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest v v (tri v v v) v v)))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest v v (tri v v v) v v)) (Base6.c1_of carry pullF pullB meet nest _ _ v v hm)) (Base6.trans meet nest pullF (nest w w (tri w w w) v v) (Base6.n23 carry pullF pullB meet nest w w (tri w w w) v v))))))) (Base6.trans meet nest pullF (nest w w w v v) (Base6.n23 carry pullF pullB meet nest w w w v v))))))) w))) w))) (tri v v v))) (pullB w w (tri v v (tri v v v)) (tri w w (tri w w w)) (Base6.c1_of carry pullF pullB meet nest _ _ w w hm))))))

include carry pullF pullB meet nest in
/-- at even length: the squares and the cubes of `P Q` and `G H`, each tied before one word, tie `P Q` and `G H` before it -/
theorem root_even {P Q G H t : Word} (h2 : K (tri P Q (tri P Q t)) (tri G H (tri G H t))) (h3 : K (tri P Q (tri P Q (tri P Q t))) (tri G H (tri G H (tri G H t)))) :
    K (tri P Q t) (tri G H t) :=
  (pullF G H (tri P Q t) (tri G H t) (pullF G H (tri G H (tri P Q t)) (tri G H (tri G H t)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4BF carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF h2)) t))) (tri P Q t))) (pullB t t (tri P Q (tri P Q (tri P Q t))) (tri G H (tri G H (tri G H t))) (Base6.c1_of carry pullF pullB meet nest _ _ t t h3)))))

include carry pullF pullB meet nest in
/-- the push at two powers of one letter: v = a^m and w = a^n, and s_5(a^m) is the fifth power of the word a^m -/
theorem push_powers {v w : Word} (h : K v w) :
    K (tri v v (tri v v v)) (tri w w (tri w w w)) :=
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ v (tri v v v) h) (carry _ _ w (tri v v v) (pullB v v v w (Base6.c1_of carry pullF pullB meet nest _ _ v v h)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ w w (Base6.c1_of carry pullF pullB meet nest _ _ v v h)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ w w (carry _ _ w v (pullB v v v w (Base6.c1_of carry pullF pullB meet nest _ _ v v h)))) (pullB v v (tri w w (tri w w v)) (tri w w (tri w w w)) (Base6.c1_of carry pullF pullB meet nest _ _ v v (Base6.c3_of carry pullF pullB meet nest _ _ w w (Base6.c3_of carry pullF pullB meet nest _ _ w w h)))))))

include carry pullF pullB meet nest in
/-- a context that carries u to p and v to q, the same rest behind, gives p ~ q from u ~ v -/
theorem context {a b u v p q r s : Word} (hu : K (tri a u b) (tri p r s)) (hv : K (tri a v b) (tri q r s)) (h : K u v) :
    K p q :=
  pullB r s _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF hu) (Base6.trans meet nest pullF (carry _ _ a b h) hv))

include carry pullF pullB meet nest in
/-- the same with two words on each side of the place -/
theorem context_even {a b c d u v p q r s : Word} (hu : K (tri a c (tri u b d)) (tri p r s)) (hv : K (tri a c (tri v b d)) (tri q r s)) (h : K u v) :
    K p q :=
  pullB r s _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF hu) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.refl meet nest pullF (tri a c (tri u b d))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a c (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.refl meet nest pullF (tri u b d))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ b d (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.refl meet nest pullF u)) (Base6.trans meet nest pullF h (Base6.refl meet nest pullF v)))) (Base6.refl meet nest pullF (tri v b d))))) (Base6.trans meet nest pullF (Base6.refl meet nest pullF (tri a c (tri v b d))) (Base6.symm meet nest pullF (Base6.refl meet nest pullF (tri a c (tri v b d))))))) hv))

end Copies
end Reproof
end Tristar3
