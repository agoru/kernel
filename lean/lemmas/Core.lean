module

prelude

/-!
# One word that carries another, and the outer places

Over the six lines of the prelude that name no letter; no exchange is used.

* Every place pushes and pulls: `refl`, `glue`, `pushF`, `pushB`, `pullF`, `pullB`.
* A tie of rows in front of one word, or behind one, holds in front of and behind every word, and one place further in:
  `behind`, `front`, `every`, `row4` to `end6`. Two words tied to nothing in front of one word or behind one, a neutral,
  are so behind and in front of every word: `neutral_behind`, `neutral_front`.
* Carrying: a word `t` carries `a` to `b` when `[t a w] ~ [b t w]`. A carrier replaced by a tied one (`carry_tie`), a
  word carried (`carry_word`), carriers in a row (`carry_act`, `carry_row`, `carry_past`, `carry_rowed`), the word
  carried to and the word carried from (`carry_to`, `carry_from`), a carrier carried (`carry_carry`, `carry_back`,
  `carry_carry_to`, `carry_carry_from`), and a row taken off again (`carry_past_back`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Tristar3
namespace Core

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}
  (pushM : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullM : ∀ a b u v : Word, K (tri a u b) (tri a v b) → K u v)
  (sym : ∀ a b : Word, K a b → K b a)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
  (tsen : ∀ a b l d e : Word, K (tri a (tri b l d) e) (tri a b (tri l d e)))
  (trans : ∀ a b c : Word, K a b → K b c → K a c)
include pushM pullM sym nest tsen trans

/-! ### The act: every place pushes and pulls -/

theorem refl (d : Word) : K d d :=
  pullM (tri d d d) d d d (trans _ _ _ (nest d d d d d) (sym _ _ (nest d d d d d)))

theorem glue (a b l d e : Word) : K (tri (tri a b l) d e) (tri a b (tri l d e)) :=
  trans _ _ _ (nest a b l d e) (tsen a b l d e)

theorem pushF (a b : Word) {u v : Word} (h : K u v) : K (tri a b u) (tri a b v) :=
  pullM a a _ _ (trans _ _ _ (sym _ _ (nest a a b u a)) (trans _ _ _ (pushM u v (tri a a b) a h) (nest a a b v a)))

theorem pushB (a b : Word) {u v : Word} (h : K u v) : K (tri u a b) (tri v a b) :=
  pullM b b _ _ (trans _ _ _ (tsen b u a b b) (trans _ _ _ (pushM u v b (tri a b b) h) (sym _ _ (tsen b v a b b))))

theorem pullF {a b u v : Word} (h : K (tri a b u) (tri a b v)) : K u v :=
  pullM (tri a a b) a u v (trans _ _ _ (nest a a b u a) (trans _ _ _ (pushM _ _ a a h) (sym _ _ (nest a a b v a))))

theorem pullB {a b u v : Word} (h : K (tri u a b) (tri v a b)) : K u v :=
  pullM b (tri a b b) u v (trans _ _ _ (sym _ _ (tsen b u a b b)) (trans _ _ _ (pushM _ _ b b h) (tsen b v a b b)))

/-! ### Rows: a tie of two rows in front of one word, or behind one, holds in front of and behind every word -/

theorem behind {p q r s w : Word} (h : K (tri p q w) (tri r s w)) (V : Word) : K (tri V p q) (tri V r s) :=
  pullB pushM pullM sym nest tsen trans (a := w) (b := V)
    (trans _ _ _ (glue pushM pullM sym nest tsen trans V p q w V) (trans _ _ _ (sym _ _ (tsen V p q w V)) (trans _ _ _ (pushM _ _ V V h) (trans _ _ _ (tsen V r s w V)
      (sym _ _ (glue pushM pullM sym nest tsen trans V r s w V))))))

theorem front {p q r s w : Word} (h : K (tri w p q) (tri w r s)) (V : Word) : K (tri p q V) (tri r s V) :=
  pullM w w _ _
    (trans _ _ _ (tsen w p q V w) (trans _ _ _ (sym _ _ (glue pushM pullM sym nest tsen trans w p q V w)) (trans _ _ _ (pushB pushM pullM sym nest tsen trans V w h) (trans _ _ _ (glue pushM pullM sym nest tsen trans w r s V w)
      (sym _ _ (tsen w r s V w))))))

theorem every {p q r s w : Word} (h : K (tri p q w) (tri r s w)) (V : Word) : K (tri p q V) (tri r s V) :=
  front pushM pullM sym nest tsen trans (behind pushM pullM sym nest tsen trans h w) V

/-- a neutral: `p q` tied to nothing in front of one word is tied to nothing behind every word -/
theorem neutral_behind {p q w : Word} (h : K (tri p q w) w) (V : Word) : K (tri V p q) V :=
  pullB pushM pullM sym nest tsen trans (a := w) (b := V)
    (trans _ _ _ (glue pushM pullM sym nest tsen trans V p q w V) (trans _ _ _ (sym _ _ (tsen V p q w V)) (pushM _ _ V V h)))

/-- a neutral behind one word is one in front of every word -/
theorem neutral_front {p q w : Word} (h : K (tri w p q) w) (V : Word) : K (tri p q V) V :=
  pullM w w _ _
    (trans _ _ _ (tsen w p q V w) (trans _ _ _ (sym _ _ (glue pushM pullM sym nest tsen trans w p q V w))
      (pushB pushM pullM sym nest tsen trans V w h)))

/-! ### Rows of four and of six: a tie of two rows of four words, or of six, in front of one word, read at every place -/

theorem row4 {p q r s p' q' r' s' w : Word} (h : K (tri p q (tri r s w)) (tri p' q' (tri r' s' w))) (V : Word) :
    K (tri (tri p q r) s V) (tri (tri p' q' r') s' V) :=
  every pushM pullM sym nest tsen trans (w := w) (trans _ _ _ (glue pushM pullM sym nest tsen trans p q r s w) (trans _ _ _ h (sym _ _ (glue pushM pullM sym nest tsen trans p' q' r' s' w)))) V

/-- in front of every word -/
theorem every4 {p q r s p' q' r' s' w : Word} (h : K (tri p q (tri r s w)) (tri p' q' (tri r' s' w))) (V : Word) :
    K (tri p q (tri r s V)) (tri p' q' (tri r' s' V)) :=
  trans _ _ _ (sym _ _ (glue pushM pullM sym nest tsen trans p q r s V)) (trans _ _ _ (row4 pushM pullM sym nest tsen trans h V) (glue pushM pullM sym nest tsen trans p' q' r' s' V))

/-- behind one word and in front of two -/
theorem in4 {p q r s p' q' r' s' w : Word} (h : K (tri p q (tri r s w)) (tri p' q' (tri r' s' w))) (x y V : Word) :
    K (tri x p (tri q r (tri s y V))) (tri x p' (tri q' r' (tri s' y V))) :=
  trans _ _ _ (sym _ _ (trans _ _ _ (tsen x (tri p q r) s y V) (tsen x p q r (tri s y V)))) (trans _ _ _ (pushM _ _ x V (row4 pushM pullM sym nest tsen trans h y))
    (trans _ _ _ (tsen x (tri p' q' r') s' y V) (tsen x p' q' r' (tri s' y V))))

/-- behind every word -/
theorem end4 {p q r s p' q' r' s' w : Word} (h : K (tri p q (tri r s w)) (tri p' q' (tri r' s' w))) (x : Word) :
    K (tri x p (tri q r s)) (tri x p' (tri q' r' s')) :=
  trans _ _ _ (sym _ _ (tsen x p q r s)) (trans _ _ _ (behind pushM pullM sym nest tsen trans (row4 pushM pullM sym nest tsen trans h w) x) (tsen x p' q' r' s'))

theorem row6 {p q r s t u p' q' r' s' t' u' w : Word}
    (h : K (tri p q (tri r s (tri t u w))) (tri p' q' (tri r' s' (tri t' u' w)))) (V : Word) :
    K (tri (tri (tri p q r) s t) u V) (tri (tri (tri p' q' r') s' t') u' V) :=
  row4 pushM pullM sym nest tsen trans (trans _ _ _ (glue pushM pullM sym nest tsen trans p q r s (tri t u w)) (trans _ _ _ h (sym _ _ (glue pushM pullM sym nest tsen trans p' q' r' s' (tri t' u' w))))) V

theorem every6 {p q r s t u p' q' r' s' t' u' w : Word}
    (h : K (tri p q (tri r s (tri t u w))) (tri p' q' (tri r' s' (tri t' u' w)))) (V : Word) :
    K (tri p q (tri r s (tri t u V))) (tri p' q' (tri r' s' (tri t' u' V))) :=
  trans _ _ _ (sym _ _ (trans _ _ _ (glue pushM pullM sym nest tsen trans (tri p q r) s t u V) (glue pushM pullM sym nest tsen trans p q r s (tri t u V)))) (trans _ _ _ (row6 pushM pullM sym nest tsen trans h V)
    (trans _ _ _ (glue pushM pullM sym nest tsen trans (tri p' q' r') s' t' u' V) (glue pushM pullM sym nest tsen trans p' q' r' s' (tri t' u' V))))

theorem in6 {p q r s t u p' q' r' s' t' u' w : Word}
    (h : K (tri p q (tri r s (tri t u w))) (tri p' q' (tri r' s' (tri t' u' w)))) (x y V : Word) :
    K (tri x p (tri q r (tri s t (tri u y V)))) (tri x p' (tri q' r' (tri s' t' (tri u' y V)))) :=
  trans _ _ _ (sym _ _ (trans _ _ _ (tsen x (tri (tri p q r) s t) u y V) (trans _ _ _ (tsen x (tri p q r) s t _) (tsen x p q r _))))
    (trans _ _ _ (pushM _ _ x V (row6 pushM pullM sym nest tsen trans h y))
      (trans _ _ _ (tsen x (tri (tri p' q' r') s' t') u' y V) (trans _ _ _ (tsen x (tri p' q' r') s' t' _) (tsen x p' q' r' _))))

theorem end6 {p q r s t u p' q' r' s' t' u' w : Word}
    (h : K (tri p q (tri r s (tri t u w))) (tri p' q' (tri r' s' (tri t' u' w)))) (x : Word) :
    K (tri x p (tri q r (tri s t u))) (tri x p' (tri q' r' (tri s' t' u'))) :=
  trans _ _ _ (sym _ _ (trans _ _ _ (tsen x (tri p q r) s t u) (tsen x p q r _))) (trans _ _ _ (behind pushM pullM sym nest tsen trans (row6 pushM pullM sym nest tsen trans h w) x)
    (trans _ _ _ (tsen x (tri p' q' r') s' t' u') (tsen x p' q' r' _)))

/-! ### Carrying: `t` carries `a` to `b` when `[t a w] ~ [b t w]` -/

/-- transport along ties -/
theorem carry_tie {t t' a a' b b' w : Word} (ht : K t t') (ha : K a a') (hb : K b b')
    (h : K (tri t a w) (tri b t w)) (V : Word) : K (tri t' a' V) (tri b' t' V) :=
  trans _ _ _ (pushB pushM pullM sym nest tsen trans a' V (sym _ _ ht)) (trans _ _ _ (pushM _ _ t V (sym _ _ ha)) (trans _ _ _ (every pushM pullM sym nest tsen trans h V)
    (trans _ _ _ (pushB pushM pullM sym nest tsen trans t V hb) (pushM _ _ b' V ht))))

/-- a word of three is carried place by place -/
theorem carry_word {t a b c a' b' c' u v w : Word} (ha : K (tri t a u) (tri a' t u)) (hb : K (tri t b v) (tri b' t v))
    (hc : K (tri t c w) (tri c' t w)) (V : Word) : K (tri t (tri a b c) V) (tri (tri a' b' c') t V) :=
  trans _ _ _ (tsen t a b c V) (trans _ _ _ (every pushM pullM sym nest tsen trans ha (tri b c V)) (trans _ _ _ (sym _ _ (tsen a' t b c V))
    (trans _ _ _ (pushM _ _ a' V (every pushM pullM sym nest tsen trans hb c)) (trans _ _ _ (tsen a' b' t c V) (trans _ _ _ (pushF pushM pullM sym nest tsen trans a' b' (every pushM pullM sym nest tsen trans hc V))
      (sym _ _ (glue pushM pullM sym nest tsen trans a' b' c' t V)))))))

/-- three carriers one after another -/
theorem carry_act {r s t a b c d u v w : Word} (hr : K (tri r c u) (tri d r u)) (hs : K (tri s b v) (tri c s v))
    (ht : K (tri t a w) (tri b t w)) (V : Word) : K (tri (tri r s t) a V) (tri d (tri r s t) V) :=
  trans _ _ _ (glue pushM pullM sym nest tsen trans r s t a V) (trans _ _ _ (pushF pushM pullM sym nest tsen trans r s (every pushM pullM sym nest tsen trans ht V)) (trans _ _ _ (sym _ _ (tsen r s b t V))
    (trans _ _ _ (pushM _ _ r V (every pushM pullM sym nest tsen trans hs t)) (trans _ _ _ (tsen r c s t V) (trans _ _ _ (every pushM pullM sym nest tsen trans hr (tri s t V))
      (sym _ _ (tsen d r s t V)))))))

/-- two carriers one after another, a row -/
theorem carry_row {s t a b c v w : Word} (hs : K (tri s b v) (tri c s v)) (ht : K (tri t a w) (tri b t w)) :
    K (tri s t a) (tri c s t) :=
  trans _ _ _ (behind pushM pullM sym nest tsen trans ht s) (every pushM pullM sym nest tsen trans hs t)

/-- a carrier with a row in front that carries on -/
theorem carry_past {m n t a b c w : Word} (hr : K (tri m n b) (tri c m n)) (ht : K (tri t a w) (tri b t w)) (V : Word) :
    K (tri (tri m n t) a V) (tri c (tri m n t) V) :=
  trans _ _ _ (glue pushM pullM sym nest tsen trans m n t a V) (trans _ _ _ (pushF pushM pullM sym nest tsen trans m n (every pushM pullM sym nest tsen trans ht V)) (trans _ _ _ (sym _ _ (glue pushM pullM sym nest tsen trans m n b t V))
    (trans _ _ _ (pushB pushM pullM sym nest tsen trans t V hr) (trans _ _ _ (glue pushM pullM sym nest tsen trans c m n t V) (sym _ _ (tsen c m n t V))))))

/-- a row that carries three words carries the word of the three -/
theorem row_word {m n a b c a' b' c' : Word} (ha : K (tri m n a) (tri a' m n)) (hb : K (tri m n b) (tri b' m n))
    (hc : K (tri m n c) (tri c' m n)) : K (tri m n (tri a b c)) (tri (tri a' b' c') m n) :=
  trans _ _ _ (sym _ _ (glue pushM pullM sym nest tsen trans m n a b c)) (trans _ _ _ (pushB pushM pullM sym nest tsen trans b c ha) (trans _ _ _ (nest a' m n b c) (trans _ _ _ (pushM _ _ a' c hb)
    (trans _ _ _ (tsen a' b' m n c) (trans _ _ _ (pushF pushM pullM sym nest tsen trans a' b' hc) (sym _ _ (glue pushM pullM sym nest tsen trans a' b' c' m n)))))))

/-- a row passed by the carrier, put in front of a word and of its image -/
theorem carry_rowed {m n t a b w : Word} (hr : K (tri m n t) (tri t m n)) (h : K (tri t a w) (tri b t w)) (V : Word) :
    K (tri t (tri m n a) V) (tri (tri m n b) t V) :=
  trans _ _ _ (sym _ _ (nest t m n a V)) (trans _ _ _ (pushB pushM pullM sym nest tsen trans a V (sym _ _ hr)) (trans _ _ _ (glue pushM pullM sym nest tsen trans m n t a V) (trans _ _ _ (pushF pushM pullM sym nest tsen trans m n (every pushM pullM sym nest tsen trans h V))
    (sym _ _ (glue pushM pullM sym nest tsen trans m n b t V)))))

/-- one word is carried to one word, up to ties -/
theorem carry_to {t a a' b b' v w : Word} (h : K (tri t a v) (tri b t v)) (h' : K (tri t a' w) (tri b' t w))
    (e : K a a') : K b b' :=
  pullB pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (every pushM pullM sym nest tsen trans h w)) (trans _ _ _ (pushM _ _ t w e) h'))

/-- and from one word -/
theorem carry_from {t a a' b b' v w : Word} (h : K (tri t a v) (tri b t v)) (h' : K (tri t a' w) (tri b' t w))
    (e : K b b') : K a a' :=
  pullM t w _ _ (trans _ _ _ (every pushM pullM sym nest tsen trans h w) (trans _ _ _ (pushB pushM pullM sym nest tsen trans t w e) (sym _ _ h')))

/-- a carrying is carried: if `s` carries `t`, `a`, `b` to `t'`, `a'`, `b'` and `t` carries `a` to `b`, then `t'`
carries `a'` to `b'` -/
theorem carry_carry {s t a b t' a' b' u v w x : Word} (ht : K (tri s t u) (tri t' s u))
    (ha : K (tri s a v) (tri a' s v)) (hb : K (tri s b w) (tri b' s w)) (h : K (tri t a x) (tri b t x)) (V : Word) :
    K (tri t' a' V) (tri b' t' V) :=
  every pushM pullM sym nest tsen trans (w := s) (trans _ _ _ (sym _ _ (behind pushM pullM sym nest tsen trans ha t')) (trans _ _ _ (sym _ _ (every pushM pullM sym nest tsen trans ht a)) (trans _ _ _ (behind pushM pullM sym nest tsen trans h s)
    (trans _ _ _ (every pushM pullM sym nest tsen trans hb t) (behind pushM pullM sym nest tsen trans ht b'))))) V

/-- and back -/
theorem carry_back {s t a b t' a' b' u v w x : Word} (ht : K (tri s t u) (tri t' s u))
    (ha : K (tri s a v) (tri a' s v)) (hb : K (tri s b w) (tri b' s w)) (h : K (tri t' a' x) (tri b' t' x)) (V : Word) :
    K (tri t a V) (tri b t V) :=
  front pushM pullM sym nest tsen trans (w := s) (trans _ _ _ (every pushM pullM sym nest tsen trans ht a) (trans _ _ _ (behind pushM pullM sym nest tsen trans ha t') (trans _ _ _ (every pushM pullM sym nest tsen trans h s) (trans _ _ _ (sym _ _ (behind pushM pullM sym nest tsen trans ht b'))
    (sym _ _ (every pushM pullM sym nest tsen trans hb t)))))) V

/-- a carrier with a row in front that carries on, and back -/
theorem carry_past_back {m n t a b c w : Word} (hr : K (tri m n b) (tri c m n))
    (h : K (tri (tri m n t) a w) (tri c (tri m n t) w)) (V : Word) : K (tri t a V) (tri b t V) :=
  every pushM pullM sym nest tsen trans (pullF pushM pullM sym nest tsen trans
    (trans _ _ _ (sym _ _ (glue pushM pullM sym nest tsen trans m n t a w)) (trans _ _ _ (h) (trans _ _ _ (sym _ _
    (nest c m n t w)) (trans _ _ _ (sym _ _ (pushB pushM pullM sym nest tsen trans t w hr)) (glue pushM pullM sym nest
    tsen trans m n b t w)))))) V

/-- of the four carryings of `carry_carry`, that of the word carried to, from the three others -/
theorem carry_carry_to {s t a b t' a' b' u v w x : Word} (ht : K (tri s t u) (tri t' s u))
    (ha : K (tri s a v) (tri a' s v)) (h : K (tri t a x) (tri b t x)) (h' : K (tri t' a' w) (tri b' t' w)) (V : Word) :
    K (tri s b V) (tri b' s V) :=
  every pushM pullM sym nest tsen trans (w := t) (trans _ _ _ (sym _ _ (behind pushM pullM sym nest tsen trans h s))
  (trans _ _ _ (every pushM pullM sym nest tsen trans ht a) (trans _ _ _ (behind pushM pullM sym nest tsen trans ha
  t') (trans _ _ _ (every pushM pullM sym nest tsen trans h' s) (sym _ _ (behind pushM pullM sym nest tsen trans ht
  b')))))) V

/-- and that of the word carried from -/
theorem carry_carry_from {s t a b t' a' b' u v w x : Word} (ht : K (tri s t u) (tri t' s u))
    (hb : K (tri s b v) (tri b' s v)) (h : K (tri t a x) (tri b t x)) (h' : K (tri t' a' w) (tri b' t' w)) (V : Word) :
    K (tri s a V) (tri a' s V) :=
  front pushM pullM sym nest tsen trans (w := t') (trans _ _ _ (sym _ _ (every pushM pullM sym nest tsen trans ht a))
  (trans _ _ _ (behind pushM pullM sym nest tsen trans h s) (trans _ _ _ (every pushM pullM sym nest tsen trans hb t)
  (trans _ _ _ (behind pushM pullM sym nest tsen trans ht b') (sym _ _ (every pushM pullM sym nest tsen trans h'
  s)))))) V

end Core
end Tristar3
