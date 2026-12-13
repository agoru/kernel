module

prelude
public import Read3

/-!
# The bonds of a shell: two far legs commute, from the four centres once their steps are read back

Four TriStars on four vertices 1, 2, 3, 4, turned the way round 1 2 3 4. A leg joins two vertices; the six legs
are any six words

    a = 21    b = 32    c = 43    d = 41    e = 31    f = 42

Every place of the act is read alike. Each TriStar stands on three vertices, and its centre is one class of three
pairs, tied in front of every word and behind it:

    on 3, 2, 1 (legs a, b, e)    [b a w] ~ [e b w] ~ [a e w]      [w b a] ~ [w e b] ~ [w a e]
    on 4, 2, 1 (legs a, f, d)    [f a w] ~ [d f w] ~ [a d w]      [w f a] ~ [w d f] ~ [w a d]
    on 4, 3, 1 (legs e, c, d)    [d c w] ~ [c e w] ~ [e d w]      [w d c] ~ [w c e] ~ [w e d]
    on 4, 3, 2 (legs b, c, f)    [c b w] ~ [f c w] ~ [b f w]      [w c b] ~ [w f c] ~ [w b f]

The mirror that exchanges the vertices 1 and 3 (`a` with `b`, `c` with `d`, `e` and `f` kept, each triplet read
backwards) keeps the TriStars on 3, 2, 1 and on 4, 3, 1, each with the centre tie of `Centre3` at its own legs
(`StarTie b e a` and `StarTie d e c`), and exchanges the two others. `ShellTie` is the positive tie with these sixteen
ties and, for each TriStar, its step in front and its step behind read back (eight rules with one premise each).

**What is proved here.**
- `whole_e`, `whole_f`: three legs that write the centre of the whole are tied with no step read back:
  `[e b d] ~ [e d b]` and `[b d f] ~ [d b f]`, all four tied to `[c b a]`; and their mirrors `whole_e'`, `whole_f'`:
  `[c a e] ~ [a c e]` and `[f c a] ~ [f a c]`. Each uses the four TriStars.
- `bond1_right`, `bond1_left`: the far legs `a` and `c` commute, behind every word, `[u c a] ~ [u a c]`, and in front,
  `[c a w] ~ [a c w]`.
- `bond2_right`, `bond2_left`: the far legs `b` and `d` commute, `[u b d] ~ [u d b]` and `[d b w] ~ [b d w]`.

Each bond reads back one step: `bond1_right` the step behind of the TriStar on 3, 2, 1, `bond2_left` its step in
front, `bond1_left` the step in front of the one on 4, 2, 1, `bond2_right` the step behind of the one on 4, 3, 2.
Without a step read back the four centres do not tie the bonds (a fact of a model, not a theorem).

Under `prelude`: no inductive type, no recursor, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

@[expose] public section

namespace Centre

open Word

/-! ## The tie of the four TriStars -/

/-- the tie of the four TriStars of the way round, each with its two steps read back -/
def ShellTie (a b c d e f : Word) (u v : Word) : Prop :=
  ∀ (R : Word → Word → Prop), (∀ (s : Word), R s s) →
    (∀ {s p q : Word}, R s p → R s q → R p q) →
    (∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v')) →
    (∀ (p q s t w : Word), R (tri (tri p q s) t w) (tri p (tri q s t) w)) →
    (∀ (p q s t w : Word), R (tri p (tri q s t) w) (tri p q (tri s t w))) →
    (∀ (w : Word), R (tri b a w) (tri e b w)) →
    (∀ (w : Word), R (tri e b w) (tri a e w)) →
    (∀ (w : Word), R (tri w b a) (tri w e b)) →
    (∀ (w : Word), R (tri w e b) (tri w a e)) →
    (∀ (w : Word), R (tri f a w) (tri d f w)) →
    (∀ (w : Word), R (tri d f w) (tri a d w)) →
    (∀ (w : Word), R (tri w f a) (tri w d f)) →
    (∀ (w : Word), R (tri w d f) (tri w a d)) →
    (∀ (w : Word), R (tri d c w) (tri c e w)) →
    (∀ (w : Word), R (tri c e w) (tri e d w)) →
    (∀ (w : Word), R (tri w d c) (tri w c e)) →
    (∀ (w : Word), R (tri w c e) (tri w e d)) →
    (∀ (w : Word), R (tri c b w) (tri f c w)) →
    (∀ (w : Word), R (tri f c w) (tri b f w)) →
    (∀ (w : Word), R (tri w c b) (tri w f c)) →
    (∀ (w : Word), R (tri w f c) (tri w b f)) →
    (∀ {u u' : Word}, R (tri b a u) (tri b a u') → R u u') →
    (∀ {u u' : Word}, R (tri u b a) (tri u' b a) → R u u') →
    (∀ {u u' : Word}, R (tri f a u) (tri f a u') → R u u') →
    (∀ {u u' : Word}, R (tri u f a) (tri u' f a) → R u u') →
    (∀ {u u' : Word}, R (tri d c u) (tri d c u') → R u u') →
    (∀ {u u' : Word}, R (tri u d c) (tri u' d c) → R u u') →
    (∀ {u u' : Word}, R (tri c b u) (tri c b u') → R u u') →
    (∀ {u u' : Word}, R (tri u c b) (tri u' c b) → R u u') →
    R u v

theorem hrefl {a b c d e f : Word} (s : Word) : ShellTie a b c d e f s s := fun _ r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  _ _ _ _ _ _ _ _ _ _ _ _ => r s

theorem hmeet {a b c d e f s p q : Word} (h : ShellTie a b c d e f s p) (k : ShellTie a b c d e f s q) : ShellTie a
  b c d e f p q :=
    fun R r m cg n1 n2 t1l1 t1l2 t1r1 t1r2 t2l1 t2l2 t2r1 t2r2 t3l1 t3l2 t3r1 t3r2 t4l1 t4l2 t4r1 t4r2 u1 o1 u2 o2
    u3 o3 u4 o4 =>
        m (h R r m cg n1 n2 t1l1 t1l2 t1r1 t1r2 t2l1 t2l2 t2r1 t2r2 t3l1 t3l2 t3r1 t3r2 t4l1 t4l2 t4r1 t4r2 u1 o1 u2
      o2 u3 o3 u4 o4)
            (k R r m cg n1 n2 t1l1 t1l2 t1r1 t1r2 t2l1 t2l2 t2r1 t2r2 t3l1 t3l2 t3r1 t3r2 t4l1 t4l2 t4r1 t4r2 u1 o1
        u2 o2 u3 o3 u4 o4)

theorem hback {a b c d e f p q : Word} (h : ShellTie a b c d e f p q) : ShellTie a b c d e f q p := hmeet h (hrefl
  p)

theorem htrans {a b c d e f p q s : Word} (h : ShellTie a b c d e f p q) (k : ShellTie a b c d e f q s) : ShellTie a
  b c d e f p s := hmeet (hback h) k

theorem hcong {a b c d e f u u' p p' v v' : Word} (hu : ShellTie a b c d e f u u') (hp : ShellTie a b c d e f p p')
  (hv : ShellTie a b c d e f v v') :
    ShellTie a b c d e f (tri u p v) (tri u' p' v') :=
    fun R r m cg n1 n2 t1l1 t1l2 t1r1 t1r2 t2l1 t2l2 t2r1 t2r2 t3l1 t3l2 t3r1 t3r2 t4l1 t4l2 t4r1 t4r2 u1 o1 u2 o2
    u3 o3 u4 o4 =>
        cg (hu R r m cg n1 n2 t1l1 t1l2 t1r1 t1r2 t2l1 t2l2 t2r1 t2r2 t3l1 t3l2 t3r1 t3r2 t4l1 t4l2 t4r1 t4r2 u1 o1
      u2 o2 u3 o3 u4 o4)
            (hp R r m cg n1 n2 t1l1 t1l2 t1r1 t1r2 t2l1 t2l2 t2r1 t2r2 t3l1 t3l2 t3r1 t3r2 t4l1 t4l2 t4r1 t4r2 u1 o1
        u2 o2 u3 o3 u4 o4)
            (hv R r m cg n1 n2 t1l1 t1l2 t1r1 t1r2 t2l1 t2l2 t2r1 t2r2 t3l1 t3l2 t3r1 t3r2 t4l1 t4l2 t4r1 t4r2 u1 o1
        u2 o2 u3 o3 u4 o4)

/-- the positive tie is inside it -/
theorem het {a b c d e f u v : Word} (h : ETie u v) : ShellTie a b c d e f u v :=
  h (ShellTie a b c d e f) hrefl hmeet hcong
    (fun p q s t w => fun _ _ _ _ n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => n1 p q s t w)
    (fun p q s t w => fun _ _ _ _ _ n2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => n2 p q s t w)

/-- the TriStar on 3, 2, 1: two writings of its centre in front of a word -/
theorem t1l1 {a b c d e f : Word} (w : Word) : ShellTie a b c d e f (tri b a w) (tri e b w) :=
  fun _ _ _ _ _ _ t1l1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => t1l1 w

/-- the TriStar on 3, 2, 1: two writings of its centre in front of a word -/
theorem t1l2 {a b c d e f : Word} (w : Word) : ShellTie a b c d e f (tri e b w) (tri a e w) :=
  fun _ _ _ _ _ _ _ t1l2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => t1l2 w

/-- the TriStar on 3, 2, 1: two writings of its centre behind a word -/
theorem t1r1 {a b c d e f : Word} (w : Word) : ShellTie a b c d e f (tri w b a) (tri w e b) :=
  fun _ _ _ _ _ _ _ _ t1r1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => t1r1 w

/-- the TriStar on 3, 2, 1: two writings of its centre behind a word -/
theorem t1r2 {a b c d e f : Word} (w : Word) : ShellTie a b c d e f (tri w e b) (tri w a e) :=
  fun _ _ _ _ _ _ _ _ _ t1r2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => t1r2 w

/-- the TriStar on 4, 2, 1: two writings of its centre in front of a word -/
theorem t2l1 {a b c d e f : Word} (w : Word) : ShellTie a b c d e f (tri f a w) (tri d f w) :=
  fun _ _ _ _ _ _ _ _ _ _ t2l1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => t2l1 w

/-- the TriStar on 4, 2, 1: two writings of its centre in front of a word -/
theorem t2l2 {a b c d e f : Word} (w : Word) : ShellTie a b c d e f (tri d f w) (tri a d w) :=
  fun _ _ _ _ _ _ _ _ _ _ _ t2l2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => t2l2 w

/-- the TriStar on 4, 2, 1: two writings of its centre behind a word -/
theorem t2r1 {a b c d e f : Word} (w : Word) : ShellTie a b c d e f (tri w f a) (tri w d f) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ t2r1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => t2r1 w

/-- the TriStar on 4, 2, 1: two writings of its centre behind a word -/
theorem t2r2 {a b c d e f : Word} (w : Word) : ShellTie a b c d e f (tri w d f) (tri w a d) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ t2r2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => t2r2 w

/-- the TriStar on 4, 3, 1: two writings of its centre in front of a word -/
theorem t3l1 {a b c d e f : Word} (w : Word) : ShellTie a b c d e f (tri d c w) (tri c e w) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ t3l1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => t3l1 w

/-- the TriStar on 4, 3, 1: two writings of its centre in front of a word -/
theorem t3l2 {a b c d e f : Word} (w : Word) : ShellTie a b c d e f (tri c e w) (tri e d w) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t3l2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ => t3l2 w

/-- the TriStar on 4, 3, 1: two writings of its centre behind a word -/
theorem t3r1 {a b c d e f : Word} (w : Word) : ShellTie a b c d e f (tri w d c) (tri w c e) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t3r1 _ _ _ _ _ _ _ _ _ _ _ _ _ => t3r1 w

/-- the TriStar on 4, 3, 1: two writings of its centre behind a word -/
theorem t3r2 {a b c d e f : Word} (w : Word) : ShellTie a b c d e f (tri w c e) (tri w e d) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t3r2 _ _ _ _ _ _ _ _ _ _ _ _ => t3r2 w

/-- the TriStar on 4, 3, 2: two writings of its centre in front of a word -/
theorem t4l1 {a b c d e f : Word} (w : Word) : ShellTie a b c d e f (tri c b w) (tri f c w) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t4l1 _ _ _ _ _ _ _ _ _ _ _ => t4l1 w

/-- the TriStar on 4, 3, 2: two writings of its centre in front of a word -/
theorem t4l2 {a b c d e f : Word} (w : Word) : ShellTie a b c d e f (tri f c w) (tri b f w) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t4l2 _ _ _ _ _ _ _ _ _ _ => t4l2 w

/-- the TriStar on 4, 3, 2: two writings of its centre behind a word -/
theorem t4r1 {a b c d e f : Word} (w : Word) : ShellTie a b c d e f (tri w c b) (tri w f c) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t4r1 _ _ _ _ _ _ _ _ _ => t4r1 w

/-- the TriStar on 4, 3, 2: two writings of its centre behind a word -/
theorem t4r2 {a b c d e f : Word} (w : Word) : ShellTie a b c d e f (tri w f c) (tri w b f) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t4r2 _ _ _ _ _ _ _ _ => t4r2 w

/-- the TriStar on 3, 2, 1: its step in front is read back -/
theorem u1 {a b c d e f u u' : Word} (h : ShellTie a b c d e f (tri b a u) (tri b a u')) : ShellTie a b c d e f u u'
  :=
    fun R r m cg n1 n2 t1l1 t1l2 t1r1 t1r2 t2l1 t2l2 t2r1 t2r2 t3l1 t3l2 t3r1 t3r2 t4l1 t4l2 t4r1 t4r2 u1 o1 u2 o2
    u3 o3 u4 o4 => u1 (h R r m cg n1 n2 t1l1 t1l2 t1r1 t1r2 t2l1 t2l2 t2r1 t2r2 t3l1 t3l2 t3r1 t3r2 t4l1 t4l2 t4r1
    t4r2 u1 o1 u2 o2 u3 o3 u4 o4)

/-- the TriStar on 3, 2, 1: its step behind is read back -/
theorem o1 {a b c d e f u u' : Word} (h : ShellTie a b c d e f (tri u b a) (tri u' b a)) : ShellTie a b c d e f u u'
  :=
    fun R r m cg n1 n2 t1l1 t1l2 t1r1 t1r2 t2l1 t2l2 t2r1 t2r2 t3l1 t3l2 t3r1 t3r2 t4l1 t4l2 t4r1 t4r2 u1 o1 u2 o2
    u3 o3 u4 o4 => o1 (h R r m cg n1 n2 t1l1 t1l2 t1r1 t1r2 t2l1 t2l2 t2r1 t2r2 t3l1 t3l2 t3r1 t3r2 t4l1 t4l2 t4r1
    t4r2 u1 o1 u2 o2 u3 o3 u4 o4)

/-- the TriStar on 4, 2, 1: its step in front is read back -/
theorem u2 {a b c d e f u u' : Word} (h : ShellTie a b c d e f (tri f a u) (tri f a u')) : ShellTie a b c d e f u u'
  :=
    fun R r m cg n1 n2 t1l1 t1l2 t1r1 t1r2 t2l1 t2l2 t2r1 t2r2 t3l1 t3l2 t3r1 t3r2 t4l1 t4l2 t4r1 t4r2 u1 o1 u2 o2
    u3 o3 u4 o4 => u2 (h R r m cg n1 n2 t1l1 t1l2 t1r1 t1r2 t2l1 t2l2 t2r1 t2r2 t3l1 t3l2 t3r1 t3r2 t4l1 t4l2 t4r1
    t4r2 u1 o1 u2 o2 u3 o3 u4 o4)

/-- the TriStar on 4, 2, 1: its step behind is read back -/
theorem o2 {a b c d e f u u' : Word} (h : ShellTie a b c d e f (tri u f a) (tri u' f a)) : ShellTie a b c d e f u u'
  :=
    fun R r m cg n1 n2 t1l1 t1l2 t1r1 t1r2 t2l1 t2l2 t2r1 t2r2 t3l1 t3l2 t3r1 t3r2 t4l1 t4l2 t4r1 t4r2 u1 o1 u2 o2
    u3 o3 u4 o4 => o2 (h R r m cg n1 n2 t1l1 t1l2 t1r1 t1r2 t2l1 t2l2 t2r1 t2r2 t3l1 t3l2 t3r1 t3r2 t4l1 t4l2 t4r1
    t4r2 u1 o1 u2 o2 u3 o3 u4 o4)

/-- the TriStar on 4, 3, 1: its step in front is read back -/
theorem u3 {a b c d e f u u' : Word} (h : ShellTie a b c d e f (tri d c u) (tri d c u')) : ShellTie a b c d e f u u'
  :=
    fun R r m cg n1 n2 t1l1 t1l2 t1r1 t1r2 t2l1 t2l2 t2r1 t2r2 t3l1 t3l2 t3r1 t3r2 t4l1 t4l2 t4r1 t4r2 u1 o1 u2 o2
    u3 o3 u4 o4 => u3 (h R r m cg n1 n2 t1l1 t1l2 t1r1 t1r2 t2l1 t2l2 t2r1 t2r2 t3l1 t3l2 t3r1 t3r2 t4l1 t4l2 t4r1
    t4r2 u1 o1 u2 o2 u3 o3 u4 o4)

/-- the TriStar on 4, 3, 1: its step behind is read back -/
theorem o3 {a b c d e f u u' : Word} (h : ShellTie a b c d e f (tri u d c) (tri u' d c)) : ShellTie a b c d e f u u'
  :=
    fun R r m cg n1 n2 t1l1 t1l2 t1r1 t1r2 t2l1 t2l2 t2r1 t2r2 t3l1 t3l2 t3r1 t3r2 t4l1 t4l2 t4r1 t4r2 u1 o1 u2 o2
    u3 o3 u4 o4 => o3 (h R r m cg n1 n2 t1l1 t1l2 t1r1 t1r2 t2l1 t2l2 t2r1 t2r2 t3l1 t3l2 t3r1 t3r2 t4l1 t4l2 t4r1
    t4r2 u1 o1 u2 o2 u3 o3 u4 o4)

/-- the TriStar on 4, 3, 2: its step in front is read back -/
theorem u4 {a b c d e f u u' : Word} (h : ShellTie a b c d e f (tri c b u) (tri c b u')) : ShellTie a b c d e f u u'
  :=
    fun R r m cg n1 n2 t1l1 t1l2 t1r1 t1r2 t2l1 t2l2 t2r1 t2r2 t3l1 t3l2 t3r1 t3r2 t4l1 t4l2 t4r1 t4r2 u1 o1 u2 o2
    u3 o3 u4 o4 => u4 (h R r m cg n1 n2 t1l1 t1l2 t1r1 t1r2 t2l1 t2l2 t2r1 t2r2 t3l1 t3l2 t3r1 t3r2 t4l1 t4l2 t4r1
    t4r2 u1 o1 u2 o2 u3 o3 u4 o4)

/-- the TriStar on 4, 3, 2: its step behind is read back -/
theorem o4 {a b c d e f u u' : Word} (h : ShellTie a b c d e f (tri u c b) (tri u' c b)) : ShellTie a b c d e f u u'
  :=
    fun R r m cg n1 n2 t1l1 t1l2 t1r1 t1r2 t2l1 t2l2 t2r1 t2r2 t3l1 t3l2 t3r1 t3r2 t4l1 t4l2 t4r1 t4r2 u1 o1 u2 o2
    u3 o3 u4 o4 => o4 (h R r m cg n1 n2 t1l1 t1l2 t1r1 t1r2 t2l1 t2l2 t2r1 t2r2 t3l1 t3l2 t3r1 t3r2 t4l1 t4l2 t4r1
    t4r2 u1 o1 u2 o2 u3 o3 u4 o4)

/-! ## The centre of the whole, written by three legs -/

/-- `[e b d]` writes the centre of the whole -/
theorem whole_e1 {a b c d e f : Word} : ShellTie a b c d e f (tri e b d) (tri c b a) :=
  htrans (hback (t1l1 d))
    (htrans (hback (htrans (t2r1 b) (t2r2 b))) (hback (htrans (t4l1 a) (t4l2 a))))

/-- `[e d b]` writes the centre of the whole -/
theorem whole_e2 {a b c d e f : Word} : ShellTie a b c d e f (tri e d b) (tri c b a) :=
  htrans (hback (t3l2 b)) (hback (t1r1 c))

/-- two writings of the centre of the whole that begin with `e` -/
theorem whole_e {a b c d e f : Word} : ShellTie a b c d e f (tri e b d) (tri e d b) :=
  htrans whole_e1 (hback whole_e2)

/-- `[b d f]` writes the centre of the whole -/
theorem whole_f1 {a b c d e f : Word} : ShellTie a b c d e f (tri b d f) (tri c b a) :=
  htrans (hback (t2r1 b)) (hback (htrans (t4l1 a) (t4l2 a)))

/-- `[d b f]` writes the centre of the whole -/
theorem whole_f2 {a b c d e f : Word} : ShellTie a b c d e f (tri d b f) (tri c b a) :=
  htrans (hback (htrans (t4r1 d) (t4r2 d))) (htrans (t3l1 b) (hback (t1r1 c)))

/-- two writings of the centre of the whole that end with `f` -/
theorem whole_f {a b c d e f : Word} : ShellTie a b c d e f (tri b d f) (tri d b f) :=
  htrans whole_f1 (hback whole_f2)

/-- the mirror of `whole_e`: `[c a e] ~ [b a d] ~ [a c e]` -/
theorem whole_e' {a b c d e f : Word} : ShellTie a b c d e f (tri c a e) (tri a c e) :=
  htrans (hback (htrans (t1r1 c) (t1r2 c)))
    (htrans (htrans (t4l1 a) (t4l2 a))
      (htrans (htrans (t2r1 b) (t2r2 b))
        (hback (htrans (t3r2 a) (hback (htrans (t1l1 d) (t1l2 d)))))))

/-- the mirror of `whole_f`: `[f c a] ~ [b a d] ~ [f a c]` -/
theorem whole_f' {a b c d e f : Word} : ShellTie a b c d e f (tri f c a) (tri f a c) :=
  htrans (t4l2 a)
    (htrans (htrans (t2r1 b) (t2r2 b))
      (hback (htrans (htrans (t2l1 c) (t2l2 c)) (htrans (htrans (t3r1 a) (t3r2 a)) (htrans (hback (t1l2 d))
        (hback (t1l1 d)))))))

/-! ## The bonds -/

/-- the far legs `a` and `c` commute behind every word -/
theorem bond1_right {a b c d e f : Word} (u : Word) : ShellTie a b c d e f (tri u c a) (tri u a c) :=
  o1 (htrans (t1r1 (tri u c a))
    (htrans (het (eN12 u c a e b))
      (htrans (hcong (hrefl u) whole_e' (hrefl b))
        (htrans (hback (het (eN12 u a c e b))) (hback (t1r1 (tri u a c)))))))

/-- the far legs `b` and `d` commute behind every word -/
theorem bond2_right {a b c d e f : Word} (u : Word) : ShellTie a b c d e f (tri u b d) (tri u d b) :=
  o4 (htrans (t4r1 (tri u b d))
    (htrans (het (eN12 u b d f c))
      (htrans (hcong (hrefl u) whole_f (hrefl c))
        (htrans (hback (het (eN12 u d b f c))) (hback (t4r1 (tri u d b)))))))

/-- the far legs `a` and `c` commute in front of every word -/
theorem bond1_left {a b c d e f : Word} (w : Word) : ShellTie a b c d e f (tri c a w) (tri a c w) :=
  u2 (htrans (t2l1 (tri c a w))
    (htrans (hback (het (eN23 d f c a w)))
      (htrans (hcong (hrefl d) whole_f' (hrefl w))
        (htrans (het (eN23 d f a c w)) (hback (t2l1 (tri a c w)))))))

/-- the far legs `b` and `d` commute in front of every word -/
theorem bond2_left {a b c d e f : Word} (w : Word) : ShellTie a b c d e f (tri d b w) (tri b d w) :=
  u1 (htrans (htrans (t1l1 (tri d b w)) (t1l2 (tri d b w)))
    (htrans (hback (het (eN23 a e d b w)))
      (htrans (hcong (hrefl a) (hback whole_e) (hrefl w))
        (htrans (het (eN23 a e b d w)) (hback (htrans (t1l1 (tri b d w)) (t1l2 (tri b d w))))))))

end Centre

#print axioms Centre.hrefl
#print axioms Centre.hmeet
#print axioms Centre.hback
#print axioms Centre.htrans
#print axioms Centre.hcong
#print axioms Centre.het
#print axioms Centre.t1l1
#print axioms Centre.t1l2
#print axioms Centre.t1r1
#print axioms Centre.t1r2
#print axioms Centre.t2l1
#print axioms Centre.t2l2
#print axioms Centre.t2r1
#print axioms Centre.t2r2
#print axioms Centre.t3l1
#print axioms Centre.t3l2
#print axioms Centre.t3r1
#print axioms Centre.t3r2
#print axioms Centre.t4l1
#print axioms Centre.t4l2
#print axioms Centre.t4r1
#print axioms Centre.t4r2
#print axioms Centre.u1
#print axioms Centre.o1
#print axioms Centre.u2
#print axioms Centre.o2
#print axioms Centre.u3
#print axioms Centre.o3
#print axioms Centre.u4
#print axioms Centre.o4
#print axioms Centre.whole_e1
#print axioms Centre.whole_e2
#print axioms Centre.whole_e
#print axioms Centre.whole_f1
#print axioms Centre.whole_f2
#print axioms Centre.whole_f
#print axioms Centre.whole_e'
#print axioms Centre.whole_f'
#print axioms Centre.bond1_right
#print axioms Centre.bond2_right
#print axioms Centre.bond1_left
#print axioms Centre.bond2_left
