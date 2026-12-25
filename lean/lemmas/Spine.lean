module

prelude

/-! The spine, rule-level: general lemmas over a tie `K` and the act `tri`, each a single theorem whose parameters
are words and whose hypotheses are the rules its chain applies, each rule stated at the words where it is applied (a
nesting at one word, a pull along one pad). No statement quantifies over a proposition or a relation other than `K`.
The same lemma is read over the prelude's lines (`SpineSix`, every rule an instance of a line) and over the cube law
(the nesting at a load, the pull along a doubled load: the shell of four, `ShellBonds`), so one proof serves both. No axiom.

- `flip2FB`, `flip4FB`, `flip6FB`: a row of two, four or six words tied to another in front of one word `t` is tied
  to it behind every word. The word `t` is a catalyst: it is put behind, the row is nested onto it, the tie is
  carried in the middle place, and `t` is pulled off with one more word.
- `flip2BF`, `flip4BF`, `flip6BF`: the converse, a row tied behind one word is tied in front of every word.
- `catalyst`: a premise `u ~ v`, carried in front of a cube `a a a`, crosses the cube to `u' ~ v'`, and the cube is
  pulled off behind, when the cube carries `u` to `u'` and `v` to `v'` in front of every word.

Every pull of the spine has one shape, the pad.
- `pad`: a tie `FL ~ FR` carried into the middle place of `[w _ e]`, the two sides regrouped to `L` and `R` in front of
  the pad `t e`, and the pad pulled off behind. The six flips are its instances: `flip2FB`, `flip4FB`, `flip6FB` the
  pad with the regroupings written as nestings; and so are `Base6.c3_of`, `Base6.n23` and `SpineSix.flip_rows`,
  `SpineSix.midpull` (`SpinePad`).
- The mirror: a lemma here is stated over any act `tri`, so it can be read at the reversed act
  `fun a b c => tri c b a`, whose carry is the carry with its outer places exchanged, whose pull behind is the pull in
  front, and whose nesting is the middle nesting read backwards. `padF` (the pull in front) is the pad at the mirror,
  written out at the act itself, with no act passed as a function of words: the carry with its outer places exchanged
  and the pull in front. `flip2BF`, `flip4BF`, `flip6BF` are `padF` with the regroupings written as middle nestings:
  the mirror images of `flip2FB`, `flip4FB`, `flip6FB`, step for step. The mirror adds no hypothesis: it is a reading
  of the same act, as the shell of four reads these lemmas at the cube law. -/

@[expose] public section

namespace Tristar3
namespace Spine

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}

/-- symmetry, from reflexivity and the meet -/
theorem symm (refl : ∀ w : Word, K w w) (meet : ∀ a b c : Word, K a c → K b c → K a b) {a b : Word}
    (h : K a b) : K b a :=
  meet b a b (refl b) h

/-- transitivity, from reflexivity and the meet -/
theorem trans (refl : ∀ w : Word, K w w) (meet : ∀ a b c : Word, K a c → K b c → K a b) {a b c : Word}
    (h1 : K a b) (h2 : K b c) : K a c :=
  meet a c b h1 (symm refl meet h2)


/-! ## The pad: the one shape of a pull -/

/-- the pad: `FL ~ FR` carried into the middle place of `[w _ e]`, the sides regrouped (`hl`, `hr`) to `L` and `R` in
front of the pad `t e`, and the pad pulled off behind. Rules: the carry, the pull behind along `t e` -/
theorem pad (refl : ∀ w : Word, K w w) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) {L R FL FR w t e : Word}
    (pb : ∀ u v : Word, K (tri u t e) (tri v t e) → K u v)
    (hl : K (tri L t e) (tri w FL e)) (hr : K (tri R t e) (tri w FR e)) (h : K FL FR) : K L R :=
  pb _ _ (trans refl meet hl (trans refl meet (carry _ _ w e h) (symm refl meet hr)))

/-- the pad read at the mirror: the pad pulled off in front, the carry taken with its outer places exchanged. Rules:
the carry, the pull in front along `e t` -/
theorem padF (refl : ∀ w : Word, K w w) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) {L R FL FR w t e : Word}
    (pf : ∀ u v : Word, K (tri e t u) (tri e t v) → K u v)
    (hl : K (tri e t L) (tri e FL w)) (hr : K (tri e t R) (tri e FR w)) (h : K FL FR) : K L R :=
  pf _ _ (trans refl meet hl (trans refl meet (carry _ _ e w h) (symm refl meet hr)))

/-! ## Flip: a row tied in front of one word is tied behind every word, and back -/

/-- a row of two words, `p q ~ p' q'` in front of the one word `t`, behind every word `w`: `[w p q] ~ [w p' q']`.
Rules: the carry, the nesting at `q` and at `q'`, the pull behind along `t e` -/
theorem flip2FB (refl : ∀ w : Word, K w w) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) {p q p' q' t e : Word}
    (nq : ∀ a b d f : Word, K (tri (tri a b q) d f) (tri a (tri b q d) f))
    (nq' : ∀ a b d f : Word, K (tri (tri a b q') d f) (tri a (tri b q' d) f))
    (pb : ∀ u v : Word, K (tri u t e) (tri v t e) → K u v)
    (h : K (tri p q t) (tri p' q' t)) (w : Word) : K (tri w p q) (tri w p' q') :=
  pad refl meet carry pb (nq w p t e) (nq' w p' t e) h

/-- a row of two words, `p q ~ p' q'` behind the one word `t`, in front of every word `w`: `[p q w] ~ [p' q' w]`.
Rules: the carry, the middle nesting at `p` and at `p'`, the pull in front along `e t` -/
theorem flip2BF (refl : ∀ w : Word, K w w) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) {p q p' q' t e : Word}
    (mp : ∀ a b d f : Word, K (tri a (tri b p d) f) (tri a b (tri p d f)))
    (mp' : ∀ a b d f : Word, K (tri a (tri b p' d) f) (tri a b (tri p' d f)))
    (pf : ∀ u v : Word, K (tri e t u) (tri e t v) → K u v)
    (h : K (tri t p q) (tri t p' q')) (w : Word) : K (tri p q w) (tri p' q' w) :=
  padF refl meet carry pf (symm refl meet (mp e t q w)) (symm refl meet (mp' e t q' w)) h

/-- a row of four words in front of one word `t`, behind every word. Rules: the carry, the nesting at the second and
the fourth word of each side, the pull behind along `t e` -/
theorem flip4FB (refl : ∀ w : Word, K w w) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) {p1 p2 p3 p4 q1 q2 q3 q4 t e : Word}
    (np2 : ∀ a b d f : Word, K (tri (tri a b p2) d f) (tri a (tri b p2 d) f))
    (np4 : ∀ a b d f : Word, K (tri (tri a b p4) d f) (tri a (tri b p4 d) f))
    (nq2 : ∀ a b d f : Word, K (tri (tri a b q2) d f) (tri a (tri b q2 d) f))
    (nq4 : ∀ a b d f : Word, K (tri (tri a b q4) d f) (tri a (tri b q4 d) f))
    (pb : ∀ u v : Word, K (tri u t e) (tri v t e) → K u v)
    (h : K (tri p1 p2 (tri p3 p4 t)) (tri q1 q2 (tri q3 q4 t))) (w : Word) :
    K (tri (tri w p1 p2) p3 p4) (tri (tri w q1 q2) q3 q4) :=
  pad refl meet carry pb (trans refl meet (np4 (tri w p1 p2) p3 t e) (np2 w p1 (tri p3 p4 t) e))
    (trans refl meet (nq4 (tri w q1 q2) q3 t e) (nq2 w q1 (tri q3 q4 t) e)) h

/-- a row of four words behind one word `t`, in front of every word. Rules: the carry, the middle nesting at the
first and the third word of each side, the pull in front along `e t` -/
theorem flip4BF (refl : ∀ w : Word, K w w) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) {p1 p2 p3 p4 q1 q2 q3 q4 t e : Word}
    (mp1 : ∀ a b d f : Word, K (tri a (tri b p1 d) f) (tri a b (tri p1 d f)))
    (mp3 : ∀ a b d f : Word, K (tri a (tri b p3 d) f) (tri a b (tri p3 d f)))
    (mq1 : ∀ a b d f : Word, K (tri a (tri b q1 d) f) (tri a b (tri q1 d f)))
    (mq3 : ∀ a b d f : Word, K (tri a (tri b q3 d) f) (tri a b (tri q3 d f)))
    (pf : ∀ u v : Word, K (tri e t u) (tri e t v) → K u v)
    (h : K (tri (tri t p1 p2) p3 p4) (tri (tri t q1 q2) q3 q4)) (w : Word) :
    K (tri p1 p2 (tri p3 p4 w)) (tri q1 q2 (tri q3 q4 w)) :=
  padF refl meet carry pf (symm refl meet (trans refl meet (mp3 e (tri t p1 p2) p4 w) (mp1 e t p2 (tri p3 p4 w))))
    (symm refl meet (trans refl meet (mq3 e (tri t q1 q2) q4 w) (mq1 e t q2 (tri q3 q4 w)))) h

/-- a row of six words in front of one word `t`, behind every word. Rules: the carry, the nesting at the second, the
fourth and the sixth word of each side, the pull behind along `t e` -/
theorem flip6FB (refl : ∀ w : Word, K w w) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    {p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 t e : Word}
    (np2 : ∀ a b d f : Word, K (tri (tri a b p2) d f) (tri a (tri b p2 d) f))
    (np4 : ∀ a b d f : Word, K (tri (tri a b p4) d f) (tri a (tri b p4 d) f))
    (np6 : ∀ a b d f : Word, K (tri (tri a b p6) d f) (tri a (tri b p6 d) f))
    (nq2 : ∀ a b d f : Word, K (tri (tri a b q2) d f) (tri a (tri b q2 d) f))
    (nq4 : ∀ a b d f : Word, K (tri (tri a b q4) d f) (tri a (tri b q4 d) f))
    (nq6 : ∀ a b d f : Word, K (tri (tri a b q6) d f) (tri a (tri b q6 d) f))
    (pb : ∀ u v : Word, K (tri u t e) (tri v t e) → K u v)
    (h : K (tri p1 p2 (tri p3 p4 (tri p5 p6 t))) (tri q1 q2 (tri q3 q4 (tri q5 q6 t)))) (w : Word) :
    K (tri (tri (tri w p1 p2) p3 p4) p5 p6) (tri (tri (tri w q1 q2) q3 q4) q5 q6) :=
  pad refl meet carry pb
    (trans refl meet (np6 (tri (tri w p1 p2) p3 p4) p5 t e)
      (trans refl meet (np4 (tri w p1 p2) p3 (tri p5 p6 t) e) (np2 w p1 (tri p3 p4 (tri p5 p6 t)) e)))
    (trans refl meet (nq6 (tri (tri w q1 q2) q3 q4) q5 t e)
      (trans refl meet (nq4 (tri w q1 q2) q3 (tri q5 q6 t) e) (nq2 w q1 (tri q3 q4 (tri q5 q6 t)) e))) h

/-- a row of six words behind one word `t`, in front of every word. Rules: the carry, the middle nesting at the
first, the third and the fifth word of each side, the pull in front along `e t` -/
theorem flip6BF (refl : ∀ w : Word, K w w) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    {p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 t e : Word}
    (mp1 : ∀ a b d f : Word, K (tri a (tri b p1 d) f) (tri a b (tri p1 d f)))
    (mp3 : ∀ a b d f : Word, K (tri a (tri b p3 d) f) (tri a b (tri p3 d f)))
    (mp5 : ∀ a b d f : Word, K (tri a (tri b p5 d) f) (tri a b (tri p5 d f)))
    (mq1 : ∀ a b d f : Word, K (tri a (tri b q1 d) f) (tri a b (tri q1 d f)))
    (mq3 : ∀ a b d f : Word, K (tri a (tri b q3 d) f) (tri a b (tri q3 d f)))
    (mq5 : ∀ a b d f : Word, K (tri a (tri b q5 d) f) (tri a b (tri q5 d f)))
    (pf : ∀ u v : Word, K (tri e t u) (tri e t v) → K u v)
    (h : K (tri (tri (tri t p1 p2) p3 p4) p5 p6) (tri (tri (tri t q1 q2) q3 q4) q5 q6)) (w : Word) :
    K (tri p1 p2 (tri p3 p4 (tri p5 p6 w))) (tri q1 q2 (tri q3 q4 (tri q5 q6 w))) :=
  padF refl meet carry pf
    (symm refl meet (trans refl meet (mp5 e (tri (tri t p1 p2) p3 p4) p6 w)
      (trans refl meet (mp3 e (tri t p1 p2) p4 (tri p5 p6 w)) (mp1 e t p2 (tri p3 p4 (tri p5 p6 w))))))
    (symm refl meet (trans refl meet (mq5 e (tri (tri t q1 q2) q3 q4) q6 w)
      (trans refl meet (mq3 e (tri t q1 q2) q4 (tri q5 q6 w)) (mq1 e t q2 (tri q3 q4 (tri q5 q6 w)))))) h

/-! ## The catalyst: a premise carried across a cube and the cube pulled off -/

/-- if the cube `a a a` carries `u` to `u'` and `v` to `v'` in front of every word (`aaa.u.W ~ u'.aaa.W`), then
`u ~ v` gives `u' ~ v'`: the premise is carried in front of the cube at the word `a`, each side crosses the cube, and
the doubled `a` is pulled off behind twice. Rules: the carry in the middle and the last place, the lift at `a`, the
pull behind along `a a` -/
theorem catalyst (refl : ∀ w : Word, K w w) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (c3 : ∀ u v a b : Word, K u v → K (tri a b u) (tri a b v)) {a u v u' v' : Word}
    (lift : ∀ p q d f : Word, K (tri (tri p q a) d f) (tri p q (tri a d f)))
    (pb : ∀ s r : Word, K (tri s a a) (tri r a a) → K s r)
    (hu : ∀ W : Word, K (tri a a (tri a u W)) (tri u' a (tri a a W)))
    (hv : ∀ W : Word, K (tri a a (tri a v W)) (tri v' a (tri a a W)))
    (h : K u v) : K u' v' :=
  pb _ _ (pb _ _ (trans refl meet (lift u' a a a)
    (trans refl meet (symm refl meet (hu a))
      (trans refl meet (c3 _ _ a a (carry _ _ a a h)) (trans refl meet (hv a) (symm refl meet (lift v' a a a)))))))

end Spine
end Tristar3
