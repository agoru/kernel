module

prelude
public import SpineCentre
public import SpineTurns

/-! Three TriStars at a host, over the eleven lines.

The host of the letter `q` (a coset of `⟨q⟩` in the tree of the amalgam, the group of Q6 modulo the lap) carries the
frames `F k q`, `k = 0, 2, 4`, with the loads `q^k a³ q^(6-k)`, `a` each letter, words of nine letters; `F 0 q` is the
frame of the cubes with the lap behind each load. Each frame holds its six clauses in front of every word, one for each
assignment of the roles front, pivot and back to its three loads (`clause_k_q_a_b`: pivot `a`, front `b`): the star table
of that TriStar. The three share the load `q⁹`. The step `q²` carries each frame to the next and the third step returns
(`ret_q_a`); the step `q³` keeps `F 0 q` and exchanges its two other loads (`half_q_a`), a half-turn; `F 0 q`
is one frame at the three hosts (`frame0_a_q_p`). The slots (`slot_k_q_a`, derived rules, not chains): a tie of the load
`a` at two of the three frames gives its tie at the third. The count, that a host of a quotient of the tree keeps one or
three slots, never two, is a statement about models, the amalgam's metatheorem, not a theorem here. The three frames are
different in Q6 at a letter `a` other than `q`, where their loads are pairwise apart (the normal form of the amalgam): a
separation in a model, never a theorem here. The middle ties `mid_q_a_b`, `b³ q⁶ a³ ~ a³ q⁶ c³` in front of every word,
are chains of exchanges and laps. Every theorem names the lines it uses and depends on no axiom. -/

@[expose] public section

namespace Tristar3
namespace Hosts

section TriStar
variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
variable (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
  (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
  (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
  (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
  (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
  (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
variable (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))

include tri F B T K carry pullF pullB eFTB eTFB eTBF meet nest in
/-- the third step `F²` returns: `FFFFFFBBB ~ BBBFFFFFF`: 2 steps -/
theorem ret_F_B :
    K (tri F F (tri F F (tri F F (tri B B B)))) (tri B B (tri B F (tri F F (tri F F F)))) :=
  (pullB F F (tri F F (tri F F (tri F F (tri B B B)))) (tri B B (tri B F (tri F F (tri F F F)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F F (tri F F (tri F F (tri B B B))) F F) (Base6.n23 carry pullF pullB meet nest F F (tri F F (tri F F (tri B B B))) F F)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (nest F F (tri F F (tri B B B)) F F)) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.n23 carry pullF pullB meet nest F F (tri F F (tri B B B)) F F)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (nest F F (tri B B B) F F))) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.n23 carry pullF pullB meet nest F F (tri B B B) F F)))) (Base6.trans meet nest pullF (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eTBF) (Base6.exch_of carry pullF pullB meet nest eFTB) (tri (tri B B B) F F)) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B (tri B B B) F F))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B (tri B B B) F) F))) (Base6.c3_of carry pullF pullB meet nest _ _ B B (carry _ _ B F (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.n23 carry pullF pullB meet nest B B B B F))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B (carry _ _ B F (Base6.symm meet nest pullF (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eTBF) (Base6.exch_of carry pullF pullB meet nest eFTB) F)))) (Base6.c3_of carry pullF pullB meet nest _ _ B B (carry _ _ B F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B (carry _ _ B F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F)))) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF (nest B F (tri F F (tri F F F)) F F)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B (tri B F (tri F F (tri F F F))) F F)) (Base6.symm meet nest pullF (nest B B (tri B F (tri F F (tri F F F))) F F)))))))

include tri F B T K carry pullF pullB eBTF eBFT eFBT meet nest in
/-- the third step `F²` returns: `FFFFFFTTT ~ TTTFFFFFF`: `ret_F_B` read at the relabelling (F, B, T) -> (F, T, B) -/
theorem ret_F_T :
    K (tri F F (tri F F (tri F F (tri T T T)))) (tri T T (tri T F (tri F F (tri F F F)))) :=
  (ret_F_B tri F T B K carry pullF pullB eFBT eBFT eBTF meet nest)

include tri F B T K carry pullF pullB eFTB eTFB eTBF meet nest in
/-- the third step `B²` returns: `BBBBBBFFF ~ FFFBBBBBB`: 2 steps -/
theorem ret_B_F :
    K (tri B B (tri B B (tri B B (tri F F F)))) (tri F F (tri F B (tri B B (tri B B B)))) :=
  (pullB F F (tri B B (tri B B (tri B B (tri F F F)))) (tri F F (tri F B (tri B B (tri B B B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest B B (tri B B (tri B B (tri F F F))) F F) (Base6.n23 carry pullF pullB meet nest B B (tri B B (tri B B (tri F F F))) F F)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B (nest B B (tri B B (tri F F F)) F F)) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.n23 carry pullF pullB meet nest B B (tri B B (tri F F F)) F F)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (nest B B (tri F F F) F F))) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.n23 carry pullF pullB meet nest B B (tri F F F) F F)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eTBF) (Base6.exch_of carry pullF pullB meet nest eFTB) (tri (tri F F F) F F))) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F F F) F F))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F (tri F F F) F) F))) (Base6.c3_of carry pullF pullB meet nest _ _ F F (carry _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.n23 carry pullF pullB meet nest F F F F F))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (carry _ _ F F (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eTBF) (Base6.exch_of carry pullF pullB meet nest eFTB) F))) (Base6.c3_of carry pullF pullB meet nest _ _ F F (carry _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B B F))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (carry _ _ F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B B) F)))) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (nest F B (tri B B (tri B B B)) F F)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F B (tri B B (tri B B B))) F F)) (Base6.symm meet nest pullF (nest F F (tri F B (tri B B (tri B B B))) F F)))))))

include tri F B T K carry pullF pullB eFTB eBFT eFBT meet nest in
/-- the third step `B²` returns: `BBBBBBTTT ~ TTTBBBBBB`: `ret_F_B` read at the relabelling (F, B, T) -> (B, T, F) -/
theorem ret_B_T :
    K (tri B B (tri B B (tri B B (tri T T T)))) (tri T T (tri T B (tri B B (tri B B B)))) :=
  (ret_F_B tri B T F K carry pullF pullB eBFT eFBT eFTB meet nest)

include tri F B T K carry pullF pullB eBTF eBFT eFBT meet nest in
/-- the third step `T²` returns: `TTTTTTFFF ~ FFFTTTTTT`: `ret_B_F` read at the relabelling (F, B, T) -> (F, T, B) -/
theorem ret_T_F :
    K (tri T T (tri T T (tri T T (tri F F F)))) (tri F F (tri F T (tri T T (tri T T T)))) :=
  (ret_B_F tri F T B K carry pullF pullB eFBT eBFT eBTF meet nest)

include tri F B T K carry pullF pullB eFTB eBFT eFBT meet nest in
/-- the third step `T²` returns: `TTTTTTBBB ~ BBBTTTTTT`: `ret_B_F` read at the relabelling (F, B, T) -> (B, T, F) -/
theorem ret_T_B :
    K (tri T T (tri T T (tri T T (tri B B B)))) (tri B B (tri B T (tri T T (tri T T T)))) :=
  (ret_B_F tri B T F K carry pullF pullB eBFT eFBT eFTB meet nest)

include tri F B K carry pullF pullB meet nest in
/-- the slot rule at the host `F`: the load `B` tied at `F 0 F` and `F 2 F` is tied at `F 2 F` and `F 4 F` -/
theorem slot_0_F_B (h : K (tri B B (tri B F (tri F F (tri F F F)))) (tri F F (tri B B (tri B F (tri F F F))))) :
    K (tri F F (tri B B (tri B F (tri F F F)))) (tri F F (tri F F (tri B B (tri B F F)))) :=
  (pullB F F _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri B B (tri B F (tri F F F))) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B F (tri F F F)) F F) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.glue_of carry pullF pullB meet nest F F F F F))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F h) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F (tri B B (tri B F F))) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri B B (tri B F F)) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.glue_of carry pullF pullB meet nest B F F F F)))))))))))

include tri F B T K carry pullF pullB eFTB eTFB eTBF meet nest in
/-- the slot rule at the host `F`: the load `B` tied at `F 2 F` and `F 4 F` is tied at `F 4 F` and `F 0 F` -/
theorem slot_2_F_B (h : K (tri F F (tri B B (tri B F (tri F F F)))) (tri F F (tri F F (tri B B (tri B F F))))) :
    K (tri F F (tri F F (tri B B (tri B F F)))) (tri B B (tri B F (tri F F (tri F F F)))) :=
  (Base6.trans meet nest pullF (pullB F F _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F (tri B B (tri B F F))) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri B B (tri B F F)) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.glue_of carry pullF pullB meet nest B F F F F))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F h) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F (tri F F (tri B B B))) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F (tri B B B)) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri B B B) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.glue_of carry pullF pullB meet nest B B B F F))))))))))) (ret_F_B tri F B T K carry pullF pullB eFTB eTFB eTBF meet nest))

include tri F B T K carry pullF pullB eFTB eTFB eTBF meet nest in
/-- the slot rule at the host `F`: the load `B` tied at `F 4 F` and `F 0 F` is tied at `F 0 F` and `F 2 F` -/
theorem slot_4_F_B (h : K (tri F F (tri F F (tri B B (tri B F F)))) (tri B B (tri B F (tri F F (tri F F F))))) :
    K (tri B B (tri B F (tri F F (tri F F F)))) (tri F F (tri B B (tri B F (tri F F F)))) :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (ret_F_B tri F B T K carry pullF pullB eFTB eTFB eTBF meet nest)) (pullB F F _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F (tri F F (tri B B B))) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F (tri B B B)) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri B B B) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.glue_of carry pullF pullB meet nest B B B F F))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F h) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri B B (tri B F (tri F F F))) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B F (tri F F F)) F F) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.glue_of carry pullF pullB meet nest F F F F F))))))))))))

include tri F T K carry pullF pullB meet nest in
/-- the slot rule at the host `F`: the load `T` tied at `F 0 F` and `F 2 F` is tied at `F 2 F` and `F 4 F` -/
theorem slot_0_F_T (h : K (tri T T (tri T F (tri F F (tri F F F)))) (tri F F (tri T T (tri T F (tri F F F))))) :
    K (tri F F (tri T T (tri T F (tri F F F)))) (tri F F (tri F F (tri T T (tri T F F)))) :=
  (pullB F F _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri T T (tri T F (tri F F F))) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T F (tri F F F)) F F) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.glue_of carry pullF pullB meet nest F F F F F))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F h) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F (tri T T (tri T F F))) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri T T (tri T F F)) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.glue_of carry pullF pullB meet nest T F F F F)))))))))))

include tri F B T K carry pullF pullB eBTF eBFT eFBT meet nest in
/-- the slot rule at the host `F`: the load `T` tied at `F 2 F` and `F 4 F` is tied at `F 4 F` and `F 0 F` -/
theorem slot_2_F_T (h : K (tri F F (tri T T (tri T F (tri F F F)))) (tri F F (tri F F (tri T T (tri T F F))))) :
    K (tri F F (tri F F (tri T T (tri T F F)))) (tri T T (tri T F (tri F F (tri F F F)))) :=
  (Base6.trans meet nest pullF (pullB F F _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F (tri T T (tri T F F))) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri T T (tri T F F)) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.glue_of carry pullF pullB meet nest T F F F F))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F h) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F (tri F F (tri T T T))) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F (tri T T T)) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri T T T) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.glue_of carry pullF pullB meet nest T T T F F))))))))))) (ret_F_T tri F B T K carry pullF pullB eBTF eBFT eFBT meet nest))

include tri F B T K carry pullF pullB eBTF eBFT eFBT meet nest in
/-- the slot rule at the host `F`: the load `T` tied at `F 4 F` and `F 0 F` is tied at `F 0 F` and `F 2 F` -/
theorem slot_4_F_T (h : K (tri F F (tri F F (tri T T (tri T F F)))) (tri T T (tri T F (tri F F (tri F F F))))) :
    K (tri T T (tri T F (tri F F (tri F F F)))) (tri F F (tri T T (tri T F (tri F F F)))) :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (ret_F_T tri F B T K carry pullF pullB eBTF eBFT eFBT meet nest)) (pullB F F _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F (tri F F (tri T T T))) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F (tri T T T)) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri T T T) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.glue_of carry pullF pullB meet nest T T T F F))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F h) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri T T (tri T F (tri F F F))) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T F (tri F F F)) F F) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.glue_of carry pullF pullB meet nest F F F F F))))))))))))

include tri F B K carry pullF pullB meet nest in
/-- the slot rule at the host `B`: the load `F` tied at `F 0 B` and `F 2 B` is tied at `F 2 B` and `F 4 B` -/
theorem slot_0_B_F (h : K (tri F F (tri F B (tri B B (tri B B B)))) (tri B B (tri F F (tri F B (tri B B B))))) :
    K (tri B B (tri F F (tri F B (tri B B B)))) (tri B B (tri B B (tri F F (tri F B B)))) :=
  (pullB B B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri F F (tri F B (tri B B B))) B B) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F B (tri B B B)) B B) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F B (tri B B B) B B) (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.glue_of carry pullF pullB meet nest B B B B B))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B h) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B B (tri F F (tri F B B))) B B) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri F F (tri F B B)) B B) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F B B) B B) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.glue_of carry pullF pullB meet nest F B B B B)))))))))))

include tri F B T K carry pullF pullB eFTB eTFB eTBF meet nest in
/-- the slot rule at the host `B`: the load `F` tied at `F 2 B` and `F 4 B` is tied at `F 4 B` and `F 0 B` -/
theorem slot_2_B_F (h : K (tri B B (tri F F (tri F B (tri B B B)))) (tri B B (tri B B (tri F F (tri F B B))))) :
    K (tri B B (tri B B (tri F F (tri F B B)))) (tri F F (tri F B (tri B B (tri B B B)))) :=
  (Base6.trans meet nest pullF (pullB B B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B B (tri F F (tri F B B))) B B) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri F F (tri F B B)) B B) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F B B) B B) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.glue_of carry pullF pullB meet nest F B B B B))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B h) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B B (tri B B (tri F F F))) B B) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B B (tri F F F)) B B) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri F F F) B B) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.glue_of carry pullF pullB meet nest F F F B B))))))))))) (ret_B_F tri F B T K carry pullF pullB eFTB eTFB eTBF meet nest))

include tri F B T K carry pullF pullB eFTB eTFB eTBF meet nest in
/-- the slot rule at the host `B`: the load `F` tied at `F 4 B` and `F 0 B` is tied at `F 0 B` and `F 2 B` -/
theorem slot_4_B_F (h : K (tri B B (tri B B (tri F F (tri F B B)))) (tri F F (tri F B (tri B B (tri B B B))))) :
    K (tri F F (tri F B (tri B B (tri B B B)))) (tri B B (tri F F (tri F B (tri B B B)))) :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (ret_B_F tri F B T K carry pullF pullB eFTB eTFB eTBF meet nest)) (pullB B B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B B (tri B B (tri F F F))) B B) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B B (tri F F F)) B B) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri F F F) B B) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.glue_of carry pullF pullB meet nest F F F B B))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B h) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri F F (tri F B (tri B B B))) B B) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F B (tri B B B)) B B) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F B (tri B B B) B B) (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.glue_of carry pullF pullB meet nest B B B B B))))))))))))

include tri B T K carry pullF pullB meet nest in
/-- the slot rule at the host `B`: the load `T` tied at `F 0 B` and `F 2 B` is tied at `F 2 B` and `F 4 B` -/
theorem slot_0_B_T (h : K (tri T T (tri T B (tri B B (tri B B B)))) (tri B B (tri T T (tri T B (tri B B B))))) :
    K (tri B B (tri T T (tri T B (tri B B B)))) (tri B B (tri B B (tri T T (tri T B B)))) :=
  (pullB B B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri T T (tri T B (tri B B B))) B B) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T B (tri B B B)) B B) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T B (tri B B B) B B) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.glue_of carry pullF pullB meet nest B B B B B))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B h) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B B (tri T T (tri T B B))) B B) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri T T (tri T B B)) B B) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T B B) B B) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.glue_of carry pullF pullB meet nest T B B B B)))))))))))

include tri F B T K carry pullF pullB eFTB eBFT eFBT meet nest in
/-- the slot rule at the host `B`: the load `T` tied at `F 2 B` and `F 4 B` is tied at `F 4 B` and `F 0 B` -/
theorem slot_2_B_T (h : K (tri B B (tri T T (tri T B (tri B B B)))) (tri B B (tri B B (tri T T (tri T B B))))) :
    K (tri B B (tri B B (tri T T (tri T B B)))) (tri T T (tri T B (tri B B (tri B B B)))) :=
  (Base6.trans meet nest pullF (pullB B B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B B (tri T T (tri T B B))) B B) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri T T (tri T B B)) B B) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T B B) B B) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.glue_of carry pullF pullB meet nest T B B B B))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B h) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B B (tri B B (tri T T T))) B B) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B B (tri T T T)) B B) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri T T T) B B) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.glue_of carry pullF pullB meet nest T T T B B))))))))))) (ret_B_T tri F B T K carry pullF pullB eFTB eBFT eFBT meet nest))

include tri F B T K carry pullF pullB eFTB eBFT eFBT meet nest in
/-- the slot rule at the host `B`: the load `T` tied at `F 4 B` and `F 0 B` is tied at `F 0 B` and `F 2 B` -/
theorem slot_4_B_T (h : K (tri B B (tri B B (tri T T (tri T B B)))) (tri T T (tri T B (tri B B (tri B B B))))) :
    K (tri T T (tri T B (tri B B (tri B B B)))) (tri B B (tri T T (tri T B (tri B B B)))) :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (ret_B_T tri F B T K carry pullF pullB eFTB eBFT eFBT meet nest)) (pullB B B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B B (tri B B (tri T T T))) B B) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B B (tri T T T)) B B) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri T T T) B B) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.glue_of carry pullF pullB meet nest T T T B B))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B h) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri T T (tri T B (tri B B B))) B B) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T B (tri B B B)) B B) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T B (tri B B B) B B) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.glue_of carry pullF pullB meet nest B B B B B))))))))))))

include tri F T K carry pullF pullB meet nest in
/-- the slot rule at the host `T`: the load `F` tied at `F 0 T` and `F 2 T` is tied at `F 2 T` and `F 4 T` -/
theorem slot_0_T_F (h : K (tri F F (tri F T (tri T T (tri T T T)))) (tri T T (tri F F (tri F T (tri T T T))))) :
    K (tri T T (tri F F (tri F T (tri T T T)))) (tri T T (tri T T (tri F F (tri F T T)))) :=
  (pullB T T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri F F (tri F T (tri T T T))) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F T (tri T T T)) T T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F T (tri T T T) T T) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.glue_of carry pullF pullB meet nest T T T T T))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T h) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T T (tri F F (tri F T T))) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri F F (tri F T T)) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F T T) T T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.glue_of carry pullF pullB meet nest F T T T T)))))))))))

include tri F B T K carry pullF pullB eBTF eBFT eFBT meet nest in
/-- the slot rule at the host `T`: the load `F` tied at `F 2 T` and `F 4 T` is tied at `F 4 T` and `F 0 T` -/
theorem slot_2_T_F (h : K (tri T T (tri F F (tri F T (tri T T T)))) (tri T T (tri T T (tri F F (tri F T T))))) :
    K (tri T T (tri T T (tri F F (tri F T T)))) (tri F F (tri F T (tri T T (tri T T T)))) :=
  (Base6.trans meet nest pullF (pullB T T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T T (tri F F (tri F T T))) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri F F (tri F T T)) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F T T) T T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.glue_of carry pullF pullB meet nest F T T T T))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T h) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T T (tri T T (tri F F F))) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T T (tri F F F)) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri F F F) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.glue_of carry pullF pullB meet nest F F F T T))))))))))) (ret_T_F tri F B T K carry pullF pullB eBTF eBFT eFBT meet nest))

include tri F B T K carry pullF pullB eBTF eBFT eFBT meet nest in
/-- the slot rule at the host `T`: the load `F` tied at `F 4 T` and `F 0 T` is tied at `F 0 T` and `F 2 T` -/
theorem slot_4_T_F (h : K (tri T T (tri T T (tri F F (tri F T T)))) (tri F F (tri F T (tri T T (tri T T T))))) :
    K (tri F F (tri F T (tri T T (tri T T T)))) (tri T T (tri F F (tri F T (tri T T T)))) :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (ret_T_F tri F B T K carry pullF pullB eBTF eBFT eFBT meet nest)) (pullB T T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T T (tri T T (tri F F F))) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T T (tri F F F)) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri F F F) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.glue_of carry pullF pullB meet nest F F F T T))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T h) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri F F (tri F T (tri T T T))) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F T (tri T T T)) T T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F T (tri T T T) T T) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.glue_of carry pullF pullB meet nest T T T T T))))))))))))

include tri B T K carry pullF pullB meet nest in
/-- the slot rule at the host `T`: the load `B` tied at `F 0 T` and `F 2 T` is tied at `F 2 T` and `F 4 T` -/
theorem slot_0_T_B (h : K (tri B B (tri B T (tri T T (tri T T T)))) (tri T T (tri B B (tri B T (tri T T T))))) :
    K (tri T T (tri B B (tri B T (tri T T T)))) (tri T T (tri T T (tri B B (tri B T T)))) :=
  (pullB T T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri B B (tri B T (tri T T T))) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B T (tri T T T)) T T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B T (tri T T T) T T) (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.glue_of carry pullF pullB meet nest T T T T T))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T h) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T T (tri B B (tri B T T))) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri B B (tri B T T)) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B T T) T T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.glue_of carry pullF pullB meet nest B T T T T)))))))))))

include tri F B T K carry pullF pullB eFTB eBFT eFBT meet nest in
/-- the slot rule at the host `T`: the load `B` tied at `F 2 T` and `F 4 T` is tied at `F 4 T` and `F 0 T` -/
theorem slot_2_T_B (h : K (tri T T (tri B B (tri B T (tri T T T)))) (tri T T (tri T T (tri B B (tri B T T))))) :
    K (tri T T (tri T T (tri B B (tri B T T)))) (tri B B (tri B T (tri T T (tri T T T)))) :=
  (Base6.trans meet nest pullF (pullB T T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T T (tri B B (tri B T T))) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri B B (tri B T T)) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B T T) T T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.glue_of carry pullF pullB meet nest B T T T T))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T h) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T T (tri T T (tri B B B))) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T T (tri B B B)) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri B B B) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.glue_of carry pullF pullB meet nest B B B T T))))))))))) (ret_T_B tri F B T K carry pullF pullB eFTB eBFT eFBT meet nest))

include tri F B T K carry pullF pullB eFTB eBFT eFBT meet nest in
/-- the slot rule at the host `T`: the load `B` tied at `F 4 T` and `F 0 T` is tied at `F 0 T` and `F 2 T` -/
theorem slot_4_T_B (h : K (tri T T (tri T T (tri B B (tri B T T)))) (tri B B (tri B T (tri T T (tri T T T))))) :
    K (tri B B (tri B T (tri T T (tri T T T)))) (tri T T (tri B B (tri B T (tri T T T)))) :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (ret_T_B tri F B T K carry pullF pullB eFTB eBFT eFBT meet nest)) (pullB T T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T T (tri T T (tri B B B))) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T T (tri B B B)) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri B B B) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.glue_of carry pullF pullB meet nest B B B T T))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T h) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri B B (tri B T (tri T T T))) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B T (tri T T T)) T T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B T (tri T T T) T T) (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.glue_of carry pullF pullB meet nest T T T T T))))))))))))

end TriStar

#print axioms ret_F_B
#print axioms ret_F_T
#print axioms ret_B_F
#print axioms ret_B_T
#print axioms ret_T_F
#print axioms ret_T_B
#print axioms slot_0_F_B
#print axioms slot_2_F_B
#print axioms slot_4_F_B
#print axioms slot_0_F_T
#print axioms slot_2_F_T
#print axioms slot_4_F_T
#print axioms slot_0_B_F
#print axioms slot_2_B_F
#print axioms slot_4_B_F
#print axioms slot_0_B_T
#print axioms slot_2_B_T
#print axioms slot_4_B_T
#print axioms slot_0_T_F
#print axioms slot_2_T_F
#print axioms slot_4_T_F
#print axioms slot_0_T_B
#print axioms slot_2_T_B
#print axioms slot_4_T_B

end Hosts
end Tristar3
