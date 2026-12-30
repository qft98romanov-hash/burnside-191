module
public import CyclicBase
public import Stage05
public import Stage07
public import Stage09
public import Stage10
public import Stage12
public import Stage13
public import Stage14
public import Stage15
public import Stage16
public import Stage17
public import Stage18
public import Stage19

@[expose] public section

-- Burnside253/Lower227Relate
section
-- SPDX-License-Identifier: GPL-3.0-only







/-! Matching a set of turns in the refined corner cube with an ordinary
cube starting at a vertex. The proof uses only the realised sides and
the ordered spans, so no 72-period reserve is required on the first cube. -/

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State swap)
open Square (Bar Span)
variable {m n k i j i' j' N M : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B A' B' O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x y a b : State}
    {F : Roots (Fin m × Bool)}

private structure Switched227 (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (N : ℕ) (p : ℕ → ℕ) (i : ℕ) (b : Bool) (A B : Config m) : Prop where
  center : if b then Square.Side T D (p i) B.w A.w (B.s i) (A.s i)
    else Square.Side T D (p i) A.w B.w (A.s i) (B.s i)
  left : ∀ t, On N t → t < i → (A.s t).start = (B.s t).start
  right : ∀ t, On N t → i < t → A.w.length - (A.s t).stop = B.w.length - (B.s t).stop

private theorem Cube227.switched (g : Cube227 T D hn N p O) (hi : On N i) (bit : a i = true) :
    Switched227 T D N p i (x i) (g.v (renameBits x (Function.update a i false)))
      (g.v (renameBits x a)) := by
  have e := g.pair hi (renameBits x a)
  have m : renameBits x (Function.update a i false) =
      Function.update (renameBits x a) i (x i) := by
    funext j
    by_cases h : j = i
    · subst j; simp [renameBits]; cases x i <;> rfl
    simp [renameBits,h]
  rw [m]
  cases z : x i
  · have k : renameBits x a i = true := by simp [renameBits,z,bit]
    rw [← k,Function.update_eq_self] at e
    exact ⟨e.side,fun t ht lt => (e.left t ht lt).same,
      fun t ht gt => Front.same (e.right t ht gt)⟩
  · have k : renameBits x a i = false := by simp [renameBits,z,bit,swap]
    rw [← k,Function.update_eq_self] at e
    exact ⟨e.side,fun t ht lt => (e.left t ht lt).same.symm,
      fun t ht gt => (Front.same (e.right t ht gt)).symm⟩

private theorem Switched227.pair {u v : Bool} (l : Switched227 T D N p i u A A')
    (r : Switched227 T D M q j v B B') (h : MatchSites N M A B i j)
    (oa : Ordered (nextRoots T hn) N p A) (ob : Ordered (nextRoots T hn) M q B)
    (oa' : Ordered (nextRoots T hn) N p A') (ob' : Ordered (nextRoots T hn) M q B')
    (sel : D.Rel = Selection.nextRel T k) (word : A.w = B.w)
    (both : u = true → v = true → ReturnUnique T D) :
    A'.w = B'.w ∧ ∀ i' j', MatchSites N M A B i' j' → MatchSites N M A' B' i' j' := by
  obtain ⟨sp,pr⟩ := h.span_period oa ob word
  have one := l.center
  have two := r.center
  rw [word,sp,pr] at one
  have center : A'.w = B'.w ∧ A'.s i = B'.s j := by
    cases u <;> cases v <;> simp only [↓reduceIte,Bool.false_eq_true] at one two
    · have e := multiplier one two rfl rfl
      rw [mul_assoc,inv_mul_cancel,mul_one] at e
      have w := (T.toTower.cls_eq_iff le_rfl).mp e.symm
      rw [T.ih6 k le_rfl _ one.can,T.ih6 k le_rfl _ two.can] at w
      have first := one.fixed_start two sel rfl rfl
      have a' := oa'.bar i h.1
      rw [w] at a'
      exact ⟨w,(a'.inject (ob'.bar _ h.2.1) first).1⟩
    · obtain ⟨w,s⟩ := Transport.undo_side two one sel
      exact ⟨w.symm,s.symm⟩
    · exact Transport.undo_side one two sel
    · exact both rfl rfl one two
  refine ⟨center.1,?_⟩
  intro i' j' h'
  refine ⟨h'.1,h'.2.1,?_⟩
  rcases lt_trichotomy i' i with lt|eq|gt
  · exact (l.left _ h'.1 lt).symm.trans (h'.2.2.trans
      (r.left _ h'.2.1 ((h'.lt h oa ob).mp lt)))
  · rw [eq,(h'.eq_iff h oa ob).mp eq,center.2]
  · have st : A'.w.length - (A'.s i').stop = B'.w.length - (B'.s j').stop := by
      rw [← l.right _ h'.1 gt,← r.right _ h'.2.1 ((h.lt h' oa ob).mp gt),word,
        h'.span oa ob word]
    have a' := oa'.bar i' h'.1
    rw [center.1] at a' st
    exact congrArg Span.start (a'.ends (ob'.bar j' h'.2.1) st)

noncomputable def Cube.corner (g : Cube T D hn N p O) : Cube227 T D hn N p O :=
  ⟨rules227 g.rules.selected,g.v,fun x => (g.reach x).refined g.rules.selected⟩

namespace Cube227
variable (g : Cube227 T D hn N p O) (f : Cube227 T D hn M q Y)

theorem relate_of {a b : State} (word : (g.v x).w = (f.v y).w)
    (bits : MatchBits N M (g.v x) (f.v y) a b)
    (both : ∀ i j, MatchSites N M (g.v x) (f.v y) i j → x i = true → y j = true →
      ReturnUnique T D) :
    (g.v (renameBits x a)).w = (f.v (renameBits y b)).w ∧
    ∀ i j, MatchSites N M (g.v x) (f.v y) i j →
      MatchSites N M (g.v (renameBits x a)) (f.v (renameBits y b)) i j := by
  by_cases h : ∃ i, i ∈ active N a
  · obtain ⟨i,mi⟩ := h
    obtain ⟨hi,ai⟩ := mem_active.mp mi
    obtain ⟨j,hij⟩ := bits.2.1 i hi ai
    have bj := (bits.1 i j hij).symm.trans ai
    obtain ⟨w,s⟩ := relate_of word
      (bits.clear hij (g.valid x).toOrdered (f.valid y).toOrdered) both
    have t := (g.switched (x:=x) hi ai).pair (f.switched (x:=y) hij.2.1 bj) (s _ _ hij)
      (g.valid _).toOrdered (f.valid _).toOrdered (g.valid _).toOrdered (f.valid _).toOrdered
      g.rules.selected w (both i j hij)
    exact ⟨t.1,fun u v e => t.2 _ _ (s _ _ e)⟩
  · have na : ∀ i, On N i → a i = false := by
      intro t ht
      cases e : a t
      · rfl
      exact (h ⟨t,mem_active.mpr ⟨ht,e⟩⟩).elim
    have nb : ∀ j, On M j → b j = false := by
      intro t ht
      cases e : b t
      · rfl
      obtain ⟨i,r⟩ := bits.2.2 _ ht e
      exact (h ⟨i,mem_active.mpr ⟨r.1,(bits.1 _ _ r).trans e⟩⟩).elim
    have ga : g.v (renameBits x a) = g.v x := by
      apply g.agree
      intro t ht
      rw [renameBits,na t ht]
      cases x t <;> rfl
    have fb : f.v (renameBits y b) = f.v y := by
      apply f.agree
      intro t ht
      rw [renameBits,nb t ht]
      cases y t <;> rfl
    rw [ga,fb]
    exact ⟨word,fun _ _ e => e⟩
termination_by (active N a).card
decreasing_by
  rw [active_minus]; exact Finset.card_erase_lt_of_mem mi

/-- The second cube may have an entirely different number of sites,
and its periods and priority data need not be indexed in the same way. -/
theorem relate_zero (word : (g.v x).w = Y.w) (bits : MatchBits N M (g.v x) Y a b) :
    (g.v (renameBits x a)).w = (f.v b).w ∧
    ∀ i j, MatchSites N M (g.v x) Y i j →
      MatchSites N M (g.v (renameBits x a)) (f.v b) i j := by
  have hb : renameBits zero b = b := rfl
  simpa only [f.start,hb] using g.relate_of f (x:=x) (y:=zero) (a:=a) (b:=b)
    (by rw [f.start]; exact word) (by rw [f.start]; exact bits)
    (fun _ _ _ _ bad => by cases bad)

end Cube227
end Burnside253.Paths.Track
end

-- Burnside253/HubCriterion
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! # A criterion for the full rank step on a single language

The tests use the old tower and the predetermined new relators. The
values of the new normalization and product decomposition are chosen
only after the language has passed the tests. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c
open LocalGeometry Action
variable {m n k w d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {S : Set (Wd m)} {f : Wd m → Wd m} {dec : Wd m → Wd m → Dec10 m}

/-- A sample is tested on the old language and the new relators alone. -/
def Demand (T : TowerFull m n 10 0 (k : ℕ∞)) (w : ℕ) (a : Wd m) : Prop :=
  Pair.Sample (setData T (Step.withRoots T)).toTower k w ((n-44)/2) a

/-- The witnessing word may have arbitrary ends. -/
def Realizes (T : TowerFull m n 10 0 (k : ℕ∞)) (a X : Wd m) : Prop :=
  ∃ Y, Conj (relN (setData T (Step.withRoots T)).Rel (k+1)) a Y ∧
    (List.replicate 10 Y).flatten <:+: X

def Powers (T : TowerFull m n 10 0 (k : ℕ∞)) (S : Set (Wd m)) (w : ℕ) : Prop :=
  ∀ a, Demand T w a → ∃ X ∈ S, Realizes T a X

/-- Neither of the newly chosen functions affects the sample test. -/
theorem Powers.samples (pow : Powers T S w) :
    Pair.Samples (setData T {carrier T S with can := f, dec := dec}).toTower
      k w ((n-44)/2) := by
  let E := {carrier T S with can := f, dec := dec}
  intro a s
  have old := s.old
  rw [setData_Can_of_le T E le_rfl] at old
  have demand : Demand T w a := by
    refine ⟨s.prim,s.live,?_,s.size,s.mark⟩
    rw [setData_Can_of_le T _ le_rfl]
    exact old
  obtain ⟨X,out,Y,hc,sub⟩ := pow a demand
  refine ⟨Y,X,hc,?_,sub⟩
  rw [setData_Can_succ T E]
  exact out

end Burnside253.Paths.Hub
end

-- Burnside253/HubDemand
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! # Initial configurations from a demand, before the language is chosen

Corollary 3.7 on the old rank gives a word with twenty literal copies
and identifies both end classes. Splicing at the two ten-copy halves
gives every exponent at least ten. The selected relators suffice for
the estimate at the ends and for indexing the actual initial word. -/
namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c Inside
variable {m n i w K : ℕ} {R : ℕ∞} {T : Tower m n 10 0 R} {a : Wd m}

/-- Version of the power shape requiring no tower at i+1. -/
private theorem old_shape (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : (i : ℕ∞) ≤ R) (prim : Primitive a) (red : CycRed a)
    (fresh : ∀ j, j ≤ i → (List.replicate n a).flatten ∉ T.Rel j)
    {F G : Wd m} (occ : F ++ (List.replicate 10 a).flatten ++ G ∈ T.Can i) :
    ∃ L U, ∀ q, 10 ≤ q → T.can i (List.replicate (q+20) a).flatten =
      L ++ (List.replicate q a).flatten ++ U := by
  obtain ⟨U,L,hu,hl,_,_,cut⟩ := T.cor_3_7 h7 h11 h12 i hi prim red fresh
  have big := h11 i hi a F G F G prim red fresh occ occ 40 (by decide)
  have middle := cut F [] G 20 20 (by decide) (by decide) (by
    rw [List.append_nil,List.append_assoc F,← rp_add]; exact big)
  rw [List.append_nil,List.append_nil,← rp_add] at middle
  let X := (List.replicate 10 a).flatten
  have both : L ++ X ++ X ++ U ∈ T.Can i := by
    rw [← middle]; exact T.can_mem i hi _
  have left : L ++ X ++ (X++U) ∈ T.Can i := by
    rw [← List.append_assoc]; exact both
  refine ⟨L,U,?_⟩
  intro q hq
  have can := h11 i hi a L (X++U) (L++X) U prim red fresh left both q hq
  apply T.can_eq_of_cls_mem hi can
  rw [T.cls_append,T.cls_append,hl,hu,T.cls_pow,T.cls_pow,T.cls_pow,
      ← pow_add,← pow_add,show 10+q+10=q+20 by omega]

/-- A sample yields the entire normalized family at the old rank. Only
IH3 and root overlap refer to the selected list at the next rank. -/
theorem Sample.old_family (hn : 110 ≤ n) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : (i : ℕ∞) ≤ R) (h3 : T.IH3At (i+1)) (h5 : RootOverlap T i)
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (hw : 21 ≤ w) (hk : 42 ≤ K) (s : Sample T i w K a) :
    ∃ L U, ∀ q, 10 ≤ q → T.can i (List.replicate (q+20) a).flatten =
      L ++ (List.replicate q a).flatten ++ U ∧
      Bounded T (i+1) w (L ++ (List.replicate q a).flatten ++ U) := by
  have bd := cube h3 s.live (by omega : 2 ≤ w) s.size
  obtain ⟨b,hb,_,pre,suf⟩ := s.mark
  let P := (List.replicate 21 b).flatten
  have hf : FracPower b P := ⟨21,List.infix_refl _⟩
  have pre' : P <+: a := (S41.pow_prefix_pow b (by omega : 21 ≤ K-21)).trans pre
  obtain ⟨A,hA,F,G,rfl⟩ := s.old
  have red : CycRed a := T.isReduced_append_self_of_pow (by decide : 2 ≤ 10)
    hi (List.infix_append F _ G) hA
  have fresh : ∀ j, j ≤ i → (List.replicate n a).flatten ∉ T.Rel j := by
    intro j hj h
    apply s.live
    rw [← Tower.mk_flatten_replicate]
    exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨j,by omega,h⟩)
  obtain ⟨L,U,h⟩ := old_shape h7 h11 h12 hi s.prim red fresh hA
  refine ⟨L,U,?_⟩
  intro q hq
  refine ⟨h q hq,?_⟩
  rw [← h q hq]
  have can := h11 i hi _ _ _ _ _ s.prim red fresh hA hA (q+20) (by omega)
  have start := S41.pow_prefix_pow a (by omega : 1 ≤ q+20)
  rw [S41.pow_one] at start
  have stop : a <:+ (List.replicate (q+20) a).flatten :=
    ⟨(List.replicate (q+19) a).flatten,Sec72.flatten_replicate_succ _ _ |>.symm⟩
  exact normalize T hn hi h7 h12 h3 h5 h9 can (List.infix_append F _ G)
    hb hf (length_flatten_replicate _ _) (pre'.trans start) (suf.trans stop)
    (by conv => rhs; rw [length_flatten_replicate]
        exact Nat.mul_le_mul (by omega : 2 ≤ q+20) pre'.length_le)
    hw (bd _)

end Burnside253.Pair
end

-- Burnside253/Three
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The three products AB, C B⁻¹ and A⁻¹ C, where C is the new
normal form of AB. The old decomposition supplies maximal free
cancellation. The three short middle words then contain all three
sides of the desired triangle. -/

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind
open FreeGroup (invRev)
open BurnsideOdd.S71d (seg seg_sub seg_mid split3 pre_take suf_drop)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C F P M Q : Wd m}

/-- The inherited ends stay outside every possible cancellation at
the junction. The middle is free of eligible tenth powers. -/
def Middle (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (A B : Wd m) : Prop :=
  ∃ P M Q, D.can (A++B) = P++M++Q ∧ P <+: A ∧ Q <:+ B ∧
    FreeMod n (setData T D).Rel 10 (k+1) M ∧
    (∀ F, F <:+ A → invRev F <+: B →
      P.length + F.length ≤ A.length ∧ Q.length + F.length ≤ B.length)

def MaxCancel (A B F : Wd m) : Prop :=
  F <:+ A ∧ invRev F <+: B ∧
    ∀ G, G <:+ A → invRev G <+: B → G.length ≤ F.length

/-- The cancellation stored by any valid decomposition is maximal,
independently of its triangle and of the rank. -/
theorem maximal_cancel {τ δ : ℕ} {Rel : ℕ → Set (Wd m)} {f : Wd m → Wd m} {d : Dec10 m}
    (h : d.Holds n τ δ Rel f k A B) : MaxCancel A B d.X := by
  obtain ⟨_,ea,eb,red,_⟩ := h
  rw [List.append_assoc] at eb
  refine ⟨⟨_,ea.symm⟩,⟨_,eb.symm⟩,?_⟩
  intro G left right
  have rg : FreeGroup.IsReduced ((d.A'++d.D₁)++(d.D₂++d.B')) := by
    rw [← red]
    exact FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem
  have inv := S71d.invRev_suffix_of_prefix right
  rw [FreeGroup.invRev_invRev] at inv
  exact S71d.cancel_bound ea eb rg left inv

theorem old_maximal_cancel (T : TowerFull m n 10 0 (k : ℕ∞))
    (ha : A ∈ T.Can k) (hb : B ∈ T.Can k) :
    MaxCancel A B (T.dec k A B).X :=
  maximal_cancel (T.ih10 _ le_rfl _ _ ha hb)

/-- In the word entering the triangle, remove exactly the old
cancellation from both factors. -/
theorem reduce_after_cancel {τ δ : ℕ} {Rel : ℕ → Set (Wd m)} {f : Wd m → Wd m} {d : Dec10 m}
    (h : d.Holds n τ δ Rel f k A B) :
    FreeGroup.reduce (A++B) = A.take (A.length-d.X.length) ++ B.drop d.X.length := by
  obtain ⟨_,ea,eb,red,_⟩ := h
  rw [List.append_assoc] at eb
  have a : A.take (A.length-d.X.length) = d.A'++d.D₁ := by
    rw [ea,List.length_append,Nat.add_sub_cancel,List.take_left]
  have b : B.drop d.X.length = d.D₂++d.B' := by
    rw [eb,← FreeGroup.invRev_length (L₁:=d.X),List.drop_left]
  rw [a,b,red]

/-- It suffices to produce a middle inherited from the two surviving
parts of the old reduction. This avoids quantifying over cancellations
when applying the criterion. -/
theorem middle_iff_old (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (ha : A ∈ T.Can k) (hb : B ∈ T.Can k) :
    Middle T D A B ↔ ∃ P M Q, D.can (A++B) = P++M++Q ∧
      P <+: (T.dec k A B).A'++(T.dec k A B).D₁ ∧
      Q <:+ (T.dec k A B).D₂++(T.dec k A B).B' ∧
      FreeMod n (setData T D).Rel 10 (k+1) M := by
  let d := T.dec k A B
  have old : d.Holds n 10 0 T.Rel (T.can k) k A B := T.ih10 _ le_rfl _ _ ha hb
  obtain ⟨suf,pre,largest⟩ := maximal_cancel old
  obtain ⟨_,ea,eb,_⟩ := old
  rw [List.append_assoc] at eb
  have p : d.A'++d.D₁ <+: A := ⟨_,ea.symm⟩
  have q : d.D₂++d.B' <:+ B := ⟨_,eb.symm⟩
  have la := congrArg List.length ea
  have lb := congrArg List.length eb
  rw [List.length_append] at la
  rw [List.length_append,FreeGroup.invRev_length] at lb
  constructor
  · rintro ⟨P,M,Q,e,l,r,fr,bound⟩
    have := bound _ suf pre
    exact ⟨P,M,Q,e,List.prefix_of_prefix_length_le l p (by change P.length ≤ (d.A'++d.D₁).length; omega),
      List.suffix_of_suffix_length_le r q (by change Q.length ≤ (d.D₂++d.B').length; omega),fr⟩
  · rintro ⟨P,M,Q,e,l,r,fr⟩
    change P <+: d.A'++d.D₁ at l
    change Q <:+ d.D₂++d.B' at r
    refine ⟨P,M,Q,e,l.trans p,r.trans q,fr,?_⟩
    intro G lg rg
    have := largest _ lg rg
    have := l.length_le
    have := r.length_le
    omega

theorem MaxCancel.prefix (h : MaxCancel (invRev A) C F) :
    invRev F <+: A ∧ invRev F <+: C ∧
    ∀ U, U <+: A → U <+: C → U.length ≤ (invRev F).length := by
  have a := prefix_invRev_of_suffix h.1
  rw [FreeGroup.invRev_invRev] at a
  refine ⟨a,h.2.1,?_⟩
  intro U left right
  simpa only [FreeGroup.invRev_length] using
    h.2.2 _ (S71d.invRev_suffix_of_prefix left) (by rw [FreeGroup.invRev_invRev];exact right)

theorem MaxCancel.suffix (h : MaxCancel B (invRev C) F) :
    F <:+ B ∧ F <:+ C ∧ ∀ U, U <:+ B → U <:+ C → U.length ≤ F.length := by
  have a := S71d.invRev_suffix_of_prefix h.2.1
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_invRev] at a
  exact ⟨h.1,a,fun U left right => h.2.2 U left (prefix_invRev_of_suffix right)⟩

theorem Basic.reverse_mem (c : Basic T D) (ha : A ∈ D.Can) : invRev A ∈ D.Can := by
  have h := S71d.can_mem_D T D c.can_ext c.ih1 (invRev A)
  rwa [c.ih7,c.ih6 _ ha] at h

theorem Basic.product_cycle (c : Basic T D) (ha : A ∈ D.Can) (hb : B ∈ D.Can)
    (e : D.can (A++B) = C) :
    C ∈ D.Can ∧ D.can (C++invRev B) = A ∧ D.can (invRev A++C) = B := by
  have hc : C ∈ D.Can := e ▸ S71d.can_mem_D T D c.can_ext c.ih1 (A++B)
  have rel := (c.ih8 (A++B) C).mpr (e.trans (c.ih6 _ hc).symm)
  rw [← FreeGroup.mul_mk] at rel
  refine ⟨hc,((c.ih8 _ _).mp ?_).trans (c.ih6 _ ha),((c.ih8 _ _).mp ?_).trans (c.ih6 _ hb)⟩
  · rw [← FreeGroup.mul_mk,← FreeGroup.inv_mk]
    exact S71d.grp_right _ _ _ _ rel
  · rw [← FreeGroup.mul_mk,← FreeGroup.inv_mk]
    exact S71d.grp_left _ _ _ _ rel

private theorem free_seg {Rel : ℕ → Set (Wd m)} {i j : ℕ}
    (e : C = P++M++Q) (fr : FreeMod n Rel 10 k M)
    (lo : i < j → P.length ≤ i) (hi : i < j → j + Q.length ≤ C.length) :
    FreeMod n Rel 10 k (seg C i j) := by
  apply fr.infix
  by_cases h : i < j
  · have eq : seg C P.length (C.length-Q.length) = M := by rw [e,seg_mid]
    rw [← eq]
    exact seg_sub C (lo h) (Nat.le_sub_of_add_le (hi h))
  · have empty : seg C i j = [] := by
      unfold seg
      exact List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
    rw [empty]
    exact List.nil_infix

private theorem tail_eq {v : ℕ} (y : Q <:+ B) (z : Q <:+ C) (le : v ≤ Q.length) :
    B.drop (B.length-v) = C.drop (C.length-v) := by
  have a := y.length_le
  have b := z.length_le
  have eq := congrArg (List.drop (Q.length-v)) ((suf_drop y).trans (suf_drop z).symm)
  rw [List.drop_drop,List.drop_drop,
    show B.length-Q.length+(Q.length-v) = B.length-v by omega,
    show C.length-Q.length+(Q.length-v) = C.length-v by omega] at eq
  exact eq

/-- Only the three local instances of the middle condition are needed.
The cancellation in the output is exactly the cancellation at rank k. -/
theorem Basic.three_at (c : Basic T D) (ha : A ∈ D.Can) (hb : B ∈ D.Can)
    (out : D.can (A++B) = C) (mC : Middle T D A B)
    (mA : Middle T D C (invRev B)) (mB : Middle T D (invRev A) C) :
    ∃ d : Dec10 m, d.Holds n 10 0 (setData T D).Rel D.can (k+1) A B ∧
      d.X = (T.dec k A B).X := by
  obtain ⟨hc,ea,eb⟩ := c.product_cycle ha hb out
  obtain ⟨P,M,Q,e,pA,qB,fM,bd⟩ := mC
  obtain ⟨P₁,M₁,Q₁,e₁,p₁C,q₁iB,f₁,_⟩ := mA
  obtain ⟨P₂,M₂,Q₂,e₂,p₂iA,q₂C,f₂,bd₂⟩ := mB
  rw [out] at e
  rw [ea] at e₁
  rw [eb] at e₂
  have pC : P <+: C := ⟨M++Q,by rw [e,List.append_assoc]⟩
  have qC : Q <:+ C := ⟨P++M,e.symm⟩
  have p₁A : P₁ <+: A := ⟨M₁++Q₁,by rw [e₁,List.append_assoc]⟩
  have q₁A : Q₁ <:+ A := ⟨P₁++M₁,e₁.symm⟩
  have p₂B : P₂ <+: B := ⟨M₂++Q₂,by rw [e₂,List.append_assoc]⟩
  have q₂B : Q₂ <:+ B := ⟨P₂++M₂,e₂.symm⟩
  let X := (T.dec k A B).X
  have old := T.ih10 k le_rfl A B (c.ih2 ha) (c.ih2 hb)
  have hx : MaxCancel A B X := maximal_cancel old
  have red : FreeGroup.reduce (A++B) = A.take (A.length-X.length) ++ B.drop X.length :=
    reduce_after_cancel old
  obtain ⟨U,uA,uC,longL⟩ : ∃ U, U <+: A ∧ U <+: C ∧
      ∀ W, W <+: A → W <+: C → W.length ≤ U.length :=
    ⟨_,(old_maximal_cancel T (c.ih2 (c.reverse_mem ha)) (c.ih2 hc)).prefix⟩
  obtain ⟨V,vB,vC,longR⟩ : ∃ V, V <:+ B ∧ V <:+ C ∧
      ∀ W, W <:+ B → W <:+ C → W.length ≤ V.length :=
    ⟨_,(old_maximal_cancel T (c.ih2 hb) (c.ih2 (c.reverse_mem hc))).suffix⟩
  have pU := longL _ pA pC
  have p₁U := longL _ p₁A p₁C
  have qV := longR _ qB qC
  have q₂V := longR _ q₂B q₂C
  obtain ⟨pa,qb⟩ := bd _ hx.1 hx.2.1
  have q₁X := hx.2.2 Q₁ q₁A (by
    simpa only [FreeGroup.invRev_invRev] using prefix_invRev_of_suffix q₁iB)
  have p₂X : P₂.length ≤ X.length := by
    simpa only [FreeGroup.invRev_length] using hx.2.2 (invRev P₂)
      (by simpa only [FreeGroup.invRev_invRev] using S71d.invRev_suffix_of_prefix p₂iA)
      (by rw [FreeGroup.invRev_invRev]; exact p₂B)
  have q₂U : Q₂.length + U.length ≤ C.length := by
    simpa only [FreeGroup.invRev_length] using (bd₂ (invRev U)
      (S71d.invRev_suffix_of_prefix uA) (by rw [FreeGroup.invRev_invRev]; exact uC)).2
  let u := min U.length (A.length-X.length)
  let v := min V.length (min (B.length-X.length) (C.length-u))
  have hu : u ≤ A.length-X.length := min_le_right _ _
  have hu' : u ≤ U.length := min_le_left _ _
  have hv : X.length ≤ B.length-v := by unfold v; omega
  have hw : u ≤ C.length-v := by unfold v; omega
  have a := S71d.take_congr_le ((pre_take uA).trans (pre_take uC).symm) hu'
  have b := tail_eq vB vC (show v ≤ V.length from min_le_left _ _)
  let D₁ := seg A u (A.length-X.length)
  let D₂ := seg B X.length (B.length-v)
  let D₃ := seg C u (C.length-v)
  let L := C.take u
  let R := C.drop (C.length-v)
  -- A side either lies inside the appropriate middle or is empty.
  have hd₁ : FreeMod n (setData T D).Rel 10 (k+1) D₁ :=
    free_seg e₁ f₁ (by unfold u; omega) (by omega)
  have hd₂ : FreeMod n (setData T D).Rel 10 (k+1) D₂ :=
    free_seg e₂ f₂ (by omega) (by unfold v; omega)
  have hd₃ : FreeMod n (setData T D).Rel 10 (k+1) D₃ :=
    free_seg e fM (by unfold u; omega) (by unfold v; omega)
  have ar : A = L++D₁++X := by
    have z := split3 A hu
    rw [a,suf_drop hx.1] at z
    exact z
  have br : B = invRev X++D₂++R := by
    have z := split3 B hv
    have eq := pre_take hx.2.1
    rw [FreeGroup.invRev_length] at eq
    rw [eq,b] at z
    exact z
  have cr : C = L++D₃++R := split3 C hw
  have red' : FreeGroup.reduce (A++B) = (L++D₁)++(D₂++R) := by
    rw [red,← S71d.take_seg A hu,← S71d.seg_drop B hv,a,b]
  have relation := (c.ih8 (A++B) C).mpr (out.trans (c.ih6 _ hc).symm)
  rw [ar,br,cr] at relation
  simp only [← FreeGroup.mul_mk,← FreeGroup.inv_mk] at relation
  have final := S71d.tri_rel _ _ _ _ _ _ _ relation
  exact ⟨⟨L,D₁,D₂,D₃,R,X⟩,⟨⟨hd₁,hd₂,hd₃,final⟩,ar,br,red',out.trans cr⟩,rfl⟩

/-- Lemma atri:three, giving the IH10 witness from the middle condition. -/
theorem Basic.three (c : Basic T D)
    (h : ∀ A B, A ∈ D.Can → B ∈ D.Can → Middle T D A B)
    (ha : A ∈ D.Can) (hb : B ∈ D.Can) :
    ∃ d : Dec10 m, d.Holds n 10 0 (setData T D).Rel D.can (k+1) A B := by
  have hc := (c.product_cycle ha hb rfl).1
  obtain ⟨d,hd,_⟩ := c.three_at ha hb rfl (h _ _ ha hb)
    (h _ _ hc (c.reverse_mem hb)) (h _ _ (c.reverse_mem ha) hc)
  exact ⟨d,hd⟩

end Burnside253.Paths.Hub
end

-- Burnside253/HubLocal
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! Exact local tests for IH10–12.  The representatives and their
normalization map are fixed throughout.  Only the decomposition of
a product is chosen after the tests. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {A B P a L₁ R₁ L₂ R₂ : Wd m}

/-- The two retained ends of a splice, with three periods on each. -/
def EndsFit (D : RankData m) (n : ℕ) (a L R : Wd m) : Prop :=
  Fits (roots D n) (n-44) (L ++ (List.replicate 3 a).flatten) ∧
  Fits (roots D n) (n-44) ((List.replicate 3 a).flatten ++ R)

/-- Each test omits the cases already supplied by the old rank or by
the mandatory small representatives. -/
structure Local (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) : Prop where
  middle : ∀ A B, A ∈ D.Can → B ∈ D.Can → T.can k (A++B) ∉ D.Can → Middle T D A B
  tail : ∀ A P, A ∈ D.Can → P <+: A → T.can k P ∉ D.Can → TailFree T D P
  splice : ∀ a : Wd m, Primitive a → CycRed a →
    (∀ j, j ≤ k+1 → (List.replicate n a).flatten ∉ (setData T D).Rel j) →
    (∀ L₁ R₁ L₂ R₂ : Wd m,
      L₁ ++ (List.replicate 10 a).flatten ++ R₁ ∈ D.Can →
      L₂ ++ (List.replicate 10 a).flatten ++ R₂ ∈ D.Can →
      ¬ EndsFit D n a L₁ R₂ →
      L₁ ++ (List.replicate 10 a).flatten ++ R₂ ∈ D.Can) ∧
    (∀ L R : Wd m, L ++ (List.replicate 10 a).flatten ++ R ∈ D.Can →
      ¬ EndsFit D n a L R →
      L ++ (List.replicate 11 a).flatten ++ R ∈ D.Can)

/-- Any valid decomposition supplies the middle test, including the
bounds for every possible overlap in the free cancellation. -/
theorem Middle.of_holds {d : Dec10 m}
    (h : d.Holds n 10 0 (setData T D).Rel D.can (k+1) A B) : Middle T D A B := by
  have max := (maximal_cancel h).2.2
  obtain ⟨tri,ea,eb,_,eq⟩ := h
  refine ⟨d.A',d.D₃,d.B',eq,⟨_,by rw [ea,List.append_assoc]⟩,
    ⟨_,eb.symm⟩,tri.2.2.1,?_⟩
  intro F l r
  have := max F l r
  rw [ea,eb]
  simp only [List.length_append,FreeGroup.invRev_length]
  omega

/-- Necessity is independent of the small-word requirement. -/
theorem Local.of_through_dec {dec : Wd m → Wd m → Dec10 m}
    (h : Step.Through12 T {D with dec := dec}) : Local T D := by
  constructor
  · intro A B ha hb _
    exact Middle.of_holds (d:=dec A B) (h.ih10 A B ha hb)
  · intro A P ha sub _
    obtain ⟨X,U,V,t,e,z⟩ := h.ih12 A P ha sub
    exact ⟨X,V,⟨U,e.symm⟩,z,t.2.2.1⟩
  · intro a pa cy fresh
    constructor
    · intro L₁ R₁ L₂ R₂ u v _
      exact h.ih11 _ _ _ _ _ pa cy fresh u v 10 le_rfl
    · intro L R u _
      exact h.ih11 _ _ _ _ _ pa cy fresh u u 11 (by decide)

theorem Local.of_through (h : Step.Through12 T D) : Local T D :=
  of_through_dec (dec:=D.dec) h

namespace Basic
variable (c : Basic T D)
include c

theorem with_dec (dec : Wd m → Wd m → Dec10 m) : Basic T {D with dec := dec} :=
  ⟨⟨c.selected,c.can_ext,c.ih1,c.ih2,c.ih4,c.ih6,c.ih7,c.ih8,c.ih9⟩,c.small⟩

theorem local_middle (h : Local T D) (ha : A ∈ D.Can) (hb : B ∈ D.Can) :
    Middle T D A B := by
  by_cases old : T.can k (A++B) ∈ D.Can
  · exact Middle.of_holds (c.product_old ha hb old)
  · exact h.middle _ _ ha hb old

theorem local_product (h : Local T D) (ha : A ∈ D.Can) (hb : B ∈ D.Can) :
    ∃ d : Dec10 m, d.Holds n 10 0 (setData T D).Rel D.can (k+1) A B :=
  c.three (fun _ _ => c.local_middle h) ha hb

theorem local_prefix (h : Local T D) (ha : A ∈ D.Can) (sub : P <+: A) :
    ∃ X U V, CanTriAt n 10 (setData T D).Rel (k+1) (k+1) U [] V ∧
      P = X++U ∧ D.can P = X++V :=
  c.prefix_cut_if (fun _ _ => c.local_product h) ha sub (h.tail A P ha sub)

/-- The argument of `splice_ends` needs only positivity of the exponent,
which is forced by freshness at rank zero. -/
private theorem splice_fitting (pa : Primitive a) (cy : CycRed a)
    (fresh : ∀ j, j ≤ k+1 → (List.replicate n a).flatten ∉ (setData T D).Rel j)
    (left : L₁ ++ (List.replicate 10 a).flatten ++ R₁ ∈ D.Can)
    (right : L₂ ++ (List.replicate 10 a).flatten ++ R₂ ∈ D.Can)
    (fit : EndsFit D n a L₁ R₂) (N : ℕ) (hN : 10 ≤ N) :
    L₁ ++ (List.replicate N a).flatten ++ R₂ ∈ D.Can := by
  have pos : 1 ≤ n := by
    by_contra! neg
    have f := fresh 0 (Nat.zero_le _)
    rw [setData_rel_of_le T D (Nat.zero_le _),T.ih3_zero,show n = 0 by omega] at f
    simp at f
  exact c.small _ (splice_fit_ends pos c.selected pa cy fresh (c.ih2 left) (c.ih2 right)
    fit.1 fit.2 N hN)

theorem local_splice (h : Local T D) (pa : Primitive a) (cy : CycRed a)
    (fresh : ∀ j, j ≤ k+1 → (List.replicate n a).flatten ∉ (setData T D).Rel j)
    (left : L₁ ++ (List.replicate 10 a).flatten ++ R₁ ∈ D.Can)
    (right : L₂ ++ (List.replicate 10 a).flatten ++ R₂ ∈ D.Can) :
    ∀ N, 10 ≤ N → L₁ ++ (List.replicate N a).flatten ++ R₂ ∈ D.Can := by
  obtain ⟨cross,extend⟩ := h.splice a pa cy fresh
  refine splice10 D.Can a ?_ ?_ left right
  · intro L R P Q u v
    by_cases fit : EndsFit D n a L Q
    · exact c.splice_fitting pa cy fresh u v fit 10 le_rfl
    · exact cross _ _ _ _ u v fit
  · intro L R u
    by_cases fit : EndsFit D n a L R
    · exact c.splice_fitting pa cy fresh u u fit 11 (by decide)
    · exact extend _ _ u fit

/-- Only the decomposition field is replaced. On noncanonical
arguments even that field is left unchanged. -/
theorem local_through (h : Local T D) : ∃ dec, Step.Through12 T {D with dec := dec} := by
  classical
  let dec := fun A B => if m : A ∈ D.Can ∧ B ∈ D.Can then
    (c.local_product h m.1 m.2).choose else D.dec A B
  refine ⟨dec,(c.with_dec dec).toCanonical,?_,?_,?_⟩
  · intro A B ha hb
    change (dec A B).Holds n 10 0 (setData T D).Rel D.can (k+1) A B
    unfold dec
    rw [dite_eq_left (show A ∈ D.Can ∧ B ∈ D.Can from ⟨ha,hb⟩)]
    exact (c.local_product h ha hb).choose_spec
  · intro a L₁ R₁ L₂ R₂ pa cy fresh left right
    exact c.local_splice h pa cy fresh left right
  · intro A P ha sub
    exact c.local_prefix h ha sub

end Basic
end Burnside253.Paths.Hub
end

-- Burnside253/FastBase
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
variable {m n k : ℕ}

/-- A splice on two full copies is nontrivial in the rank-k quotient. -/
def Mix (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop :=
  ∀ {a Z L R P Q : Wd m}, Primitive a → CycRed a → Selection.Fresh T k a →
    Z ∈ T.Can k → ten a <:+: Z →
    joinAt a 2 L R ∈ T.Can k → joinAt a 2 P Q ∈ T.Can k → FreeGroup.mk (joinAt a 2 L Q) ∉ relN T.Rel k

end Burnside253.Paths.Hub

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
variable {m k : ℕ} {R S : ℕ → Set (Wd m)}

theorem same_kernel (e : ∀ j, j ≤ k → R j = S j) : relN R k = relN S k := by
  have eq : {w | ∃ j, j ≤ k ∧ w ∈ R j} = {w | ∃ j, j ≤ k ∧ w ∈ S j} := by
    ext w
    constructor
    · rintro ⟨j,hj,mem⟩
      exact ⟨j,hj,by rwa [←e j hj]⟩
    rintro ⟨j,hj,mem⟩
    exact ⟨j,hj,by rwa [e j hj]⟩
  rw [relN,relN,eq]
end Burnside253.Paths.Hub

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
variable {m n k : ℕ}

/-- Six copies of a fresh root suffice for a canonical splice
whenever ten copies occur in some canonical word. -/
class Splice6 (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop where
  get : ∀ {a Z L R P Q : Wd m}, Primitive a → CycRed a → Selection.Fresh T k a →
    Z ∈ T.Can k → ten a <:+: Z →
    joinAt a 6 L R ∈ T.Can k → joinAt a 6 P Q ∈ T.Can k → joinAt a 6 L Q ∈ T.Can k
end Burnside253.Paths.Hub
end

-- Burnside253/FastCost
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a b L U R S X G Y B P V Q H : Wd m}

theorem Ready.no_overshoot (h : Ready T D L U R a S) (mix : Mix T) (pos : 2 ≤ n)
    (base : B++V++H = invRev S) (big : 11*a.length ≤ V.length)
    (root : Selection.Root T k b) (fr : FracPower b (P++V++Q))
    (old : X++P++(V++Q++Y) ∈ T.Can k)
    (cls : (setData T D).toTower.cls k L * (setData T D).toTower.cls k B =
          (setData T D).toTower.cls k (X++P)) :
    P.length < B.length + 2*a.length := by
  have r := h.root.inverse le_rfl
  have eq : B++V++(H++invRev U) = (List.replicate n (invRev a)).flatten := by
    rw [← List.append_assoc,base,← FreeGroup.invRev_append,h.eq,S41.invRev_pow]
  obtain ⟨N,pref,_,_,_⟩ := align h.pos r root eq (by rw [FreeGroup.invRev_length];omega) fr
  by_contra! bad
  have le : 2 ≤ N := by
    have t := pref.length_le
    rw [List.length_append,length_flatten_replicate,FreeGroup.invRev_length] at t
    by_contra! small
    have := Nat.mul_le_mul_right a.length (show N ≤ 1 by omega)
    have := h.root.prim.length_pos
    omega
  have sub : (List.replicate 2 (invRev a)).flatten ++ B <:+ P := by
    refine List.suffix_of_suffix_length_le ?_ pref ?_
    · obtain ⟨F,hF⟩ := TowerFull.pow_suffix_le (a:=invRev a) le
      exact ⟨F,by rw [← List.append_assoc,hF]⟩
    · rw [List.length_append,length_flatten_replicate,FreeGroup.invRev_length];omega
  obtain ⟨C,ec⟩ := sub
  obtain ⟨F,hF⟩ : (List.replicate 2 a).flatten <+: U :=
    List.prefix_of_prefix_length_le (S41.pow_prefix_pow a pos) ⟨S,h.eq⟩ (by
      rw [length_flatten_replicate];have := h.large;omega)
  obtain ⟨Z,z,t⟩ := r.long
  have tenZ : ten (invRev a) <:+: Z :=
    (S41.pow_prefix_pow _ (by omega : 10 ≤ 10*n)).isInfix.trans t
  have left : joinAt (invRev a) 2 (X++C) (B++V++Q++Y) ∈ T.Can k := by
    rw [← ec] at old
    simpa only [joinAt,List.append_assoc] using old
  have right : joinAt (invRev a) 2 (invRev R++invRev F) (invRev L) ∈ T.Can k := by
    have ok := T.invRev_mem_can le_rfl h.can
    rw [← hF] at ok
    simpa only [FreeGroup.invRev_append,S41.invRev_pow,List.append_assoc,joinAt] using ok
  have nz := mix r.prim r.red r.fresh z tenZ left right
  rw [same_kernel (S:=(setData T D).Rel) (fun j hj => (setData_rel_of_le T D hj).symm)] at nz
  apply nz
  apply (Tower.cls_eq_one_iff (setData T D).toTower _ _).mp
  rw [←ec,←List.append_assoc,←List.append_assoc,Tower.cls_append] at cls
  have eql := mul_right_cancel cls
  rw [joinAt,Tower.cls_append,←eql,Tower.cls_invRev,mul_inv_cancel]

theorem Ready.margins8 (h : Ready T D L U R a S) (mix : Mix T)
    (pos : 2 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    {L' d₁ d₂ d₃ e₁ e₂ e₃ R' : Wd m}
    (cut : ((setData T D).toTower.ctxS (k+1) 10).Type2 L R (invRev S) L' d₁ d₂ d₃ V e₁ e₂ e₃ R')
    (hp : L'++d₃ = X++P) (hq : e₃++R' = Q++Y)
    (hm : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc X (P++V++Q) Y) :
    P.length < d₂.length+2*a.length ∧ Q.length < e₁.length+2*a.length := by
  have big := (h.margins sel cut hp hq hm).2.2.2.2.1
  have corr : Corresponds T D L R S X (P++V++Q) Y :=
    ⟨hm,_,_,_,_,_,_,_,_,_,_,_,cut,hp,hq,rfl⟩
  have old : X++(P++V++Q)++Y ∈ T.Can k := by
    rw [←corr.result];exact T.toTower.can_mem _ le_rfl _
  constructor
  · obtain ⟨b,hb,f⟩ := hm.1
    refine h.no_overshoot (X:=X) (Y:=Y) mix pos cut.hv.symm big ((at_root sel h.pos).mp hb) f ?_ ?_
    · simpa only [List.append_assoc] using old
    · have et := (setData T D).toTower.triAt_cls (i:=k) cut.triD
      rw [←hp,cut.hL,Tower.cls_append,Tower.cls_append,←et,mul_assoc]
  · have hr := h.mirror_edge sel
    have occ := reverse_occ h.pos sel hm
    rw [FreeGroup.invRev_append,FreeGroup.invRev_append,← List.append_assoc] at occ
    obtain ⟨b,hb,f⟩ := occ.1
    have res : (invRev Q).length < (invRev e₁).length+2*((invRev a).rotate S.length).length := by
      refine hr.no_overshoot (X:=invRev Y) (Y:=invRev X) (H:=invRev d₂) mix pos ?_ ?_
        ((at_root sel h.pos).mp hb) f ?_ ?_
      · simp only [cut.hv,FreeGroup.invRev_append,List.append_assoc]
      · simpa only [List.length_rotate,FreeGroup.invRev_length] using big
      · simpa only [FreeGroup.invRev_append,List.append_assoc] using T.invRev_mem_can le_rfl old
      · have et := (setData T D).toTower.triAt_cls (i:=k) cut.triE
        rw [← FreeGroup.invRev_append,←hq,cut.hR]
        simp only [Tower.cls_invRev,Tower.cls_append,←et,mul_inv_rev,mul_assoc]
    simpa only [List.length_rotate,FreeGroup.invRev_length] using res

theorem Ready.cost8 (h : Ready T D L U R a S) (mix : Mix T) (pos : 2 ≤ n)
    (sel : D.Rel = Selection.nextRel T k) (g : Corresponds T D L R S X G Y) :
    U.length+G.length+2 ≤ n*a.length+4*a.length := by
  obtain ⟨hm,_,_,_,_,_,_,_,_,_,_,_,cut,hp,hq,rfl⟩ := g
  obtain ⟨x,y⟩ := h.margins8 mix pos sel cut hp hq hm
  have size := congrArg List.length h.eq
  have e := congrArg List.length cut.hv
  simp only [List.length_append,length_flatten_replicate,FreeGroup.invRev_length] at size e ⊢
  omega

theorem Square.Side.cost8 {p : ℕ} {A B : Wd m} {I J : Square.Span}
    (h : Square.Side T D p A B I J) (mix : Mix T) (pos : 2 ≤ n)
    (sel : D.Rel = Selection.nextRel T k) :
    I.width+J.width+2 ≤ n*p+4*p := by
  obtain ⟨_,_,_,_,_,_,_,_,t,g,rfl,_,_,_,_,u,w⟩ := h
  rw [u,w]; exact t.cost8 mix pos sel g
end Burnside253.Paths
end

-- Burnside253/NearFork
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The actual first product and its return through the opposite periodic line. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ}

def RecoverArm (T : TowerFull m n 10 0 (k : ℕ∞)) (A D W b : Wd m) : Prop :=
  ∃ K J U, D++W++invRev K ∈ T.Can k ∧ K++invRev W++(J++U)∈T.Can k ∧
    FracPower b (invRev J++W) ∧ 12*b.length ≤ J.length ∧
    T.can k ((D++W++invRev K)++(K++invRev W++(J++U)))=A

end Burnside253.Paths.WindowTurn
end

-- Burnside253/NearReturn
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {F H R a S X Y C W b P V Q : Wd m}

def ForkPay (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop :=
  ∀ {a b C W I : Wd m}, Selection.Root T k a → Selection.Root T k b →
    a.length < b.length → C++W <+: (List.replicate n a).flatten →
    115*a.length < C.length+W.length → FracPower b W →
    I <+: (List.replicate n a).flatten → I.length < 2*a.length →
    C.length < I.length + 103*a.length →
    (∀ {L R P Q : Wd m}, L++I++R ∈ T.Can k → P++I++Q ∈ T.Can k →
      FreeGroup.mk (L++I++Q) ∉ relN T.Rel k) ∨
    (∀ {F V J K U : Wd m}, FracPower a V → 8*a.length < V.length →
      FracPower (invRev b) J → 9*b.length ≤ J.length →
      F++V++K ∈ T.Can k → invRev K++(J++U) ∈ T.Can k →
      (∀ c X Y, F++V=X++[c] → J++U=invRev [c]++Y → False) →
      F++V.take 1 <+: T.can k ((F++V++K)++(invRev K++(J++U))))

private theorem pair_cut (P Q : Wd m) : ∃ L I R, P = L++I ∧ Q=invRev I++R ∧
    ∀ c X Y, L=X++[c] → R=invRev [c]++Y → False := by
  by_cases step : ∃ c X Y, P=X++[c] ∧ Q=invRev [c]++Y
  · obtain ⟨c,X,Y,rfl,rfl⟩ := step
    obtain ⟨L,I,R,h,g,test⟩ := pair_cut X Y
    exact ⟨L,I++[c],R,by rw [h,List.append_assoc],by rw [FreeGroup.invRev_append,g,List.append_assoc],test⟩
  exact ⟨P,[],Q,by simp,by simp [invRev], fun c X Y u v => step ⟨c,X,Y,u,v⟩⟩
termination_by P.length
decreasing_by simp_all only [List.length_append,List.length_singleton];omega

theorem near_limit (one : 1 ≤ n) (ha : Selection.Root T k a) (hb : Selection.Root T k b)
    (ne : a.length < b.length) (fa : FracPower a W) (fb : FracPower b W) :
    W.length < 11*a.length := by
  obtain ⟨r,x⟩ := (frac_iff ha.prim [] W []).mp fa
  obtain ⟨s,y⟩ := (frac_iff hb.prim [] W []).mp fb
  have cx : (nextRoots T one).family.current (lineOf a ha.prim r) := ⟨_,ha,r,rfl⟩
  have cy : (nextRoots T one).family.current (lineOf b hb.prim s) := ⟨_,hb,s,rfl⟩
  have diff : lineOf a ha.prim r ≠ lineOf b hb.prim s := fun e =>
    ne.ne (congrArg Line.p e)
  have z := (overlap cx cy diff (x.common y le_rfl le_rfl le_rfl le_rfl)).1
  rw [Nat.add_sub_cancel_left] at z
  exact z

private theorem pair_join {J U Z : Wd m} (fv : 0 < V.length) (fj : 0 < J.length)
    (test : ∀ c X Y, Z++V=X++[c] → J=invRev [c]++Y → False) :
    ∀ c X Y, F++Z++V=X++[c] → J++U=invRev [c]++Y → False := by
  intro c X Y u v
  rw [List.append_assoc] at u
  have lt : [c] <:+ Z++V := List.suffix_of_suffix_length_le
    (show [c] <:+ F++(Z++V) from ⟨X,u.symm⟩) (List.suffix_append _ _)
    (by rw [List.length_singleton,List.length_append];omega)
  have rt : invRev [c] <+: J := List.prefix_of_prefix_length_le
    (show invRev [c] <+: J++U from ⟨Y,v.symm⟩) (List.prefix_append _ _)
    (by rw [FreeGroup.invRev_length,List.length_singleton];omega)
  obtain ⟨L,l⟩ := lt
  obtain ⟨R,r⟩ := rt
  exact test c L R l.symm r.symm

theorem RecoverArm.no_high (h : RecoverArm T (F++H++R) (F++C) W b)
    (ready : Ready T (withRoots T) F H R a S)
    (sub : C++W <+: (List.replicate n a).flatten)
    (large : 115*a.length < C.length+W.length)
    (hb : Selection.Root T k b) (lt : a.length < b.length)
    (a1 : 10*a.length < W.length)
    (sh : H.length ≤ 95*a.length)
    (back : ∀ {F V J K U : Wd m}, FracPower a V → 8*a.length < V.length →
      FracPower (invRev b) J → 9*b.length ≤ J.length →
      F++V++K ∈ T.Can k → invRev K++(J++U) ∈ T.Can k →
      (∀ c X Y, F++V=X++[c] → J++U=invRev [c]++Y → False) →
      F++V.take 1 <+: T.can k ((F++V++K)++(invRev K++(J++U)))) : False := by
  obtain ⟨K,J,U,old,other,pow,wide,eq⟩ := h
  obtain ⟨L,I,J',c,j,test⟩ := pair_cut C J
  have fis : I++W <:+: C++W := by rw [c,List.append_assoc];exact List.infix_append_right
  have pf : FracPower a (I++W) := ⟨n,fis.trans sub.isInfix⟩
  have pg := Sec72.fracPower_infix pow (show I++W <:+: invRev J++W by
    rw [j,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc];exact List.infix_append_right)
  have cap := near_limit ready.pos ready.root hb lt pf pg
  rw [List.length_append] at cap
  rw [j,List.length_append,FreeGroup.invRev_length] at wide
  rw [c,List.length_append] at large
  have ls : L <+: (List.replicate n a).flatten := (List.prefix_append L I).trans
    ((List.prefix_append _ _).trans (by rw [← c];exact sub))
  obtain ⟨V,hv⟩ := List.prefix_of_prefix_length_le
    (show H <+: (List.replicate n a).flatten from ⟨S,ready.eq⟩) ls (by omega)
  have size := congrArg List.length hv
  rw [List.length_append] at size
  have pv : FracPower a V := ⟨n,(show V <:+: L by rw [←hv];exact List.infix_append_right).trans ls.isInfix⟩
  have pJ : FracPower (invRev b) J' := Sec72.fracPower_infix (fracPower_invRev pow) (by
    rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,j]
    exact List.infix_append_right.trans List.infix_append_right)
  let T₀ := I++W++invRev K
  have eL : F++C++W++invRev K = F++H++V++T₀ := by simp only [T₀,c,←hv,List.append_assoc]
  have eR : K++invRev W++(J++U) = invRev T₀++(J'++U) := by
    simp only [T₀,j,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
  rw [eL,eR] at eq
  rw [eL] at old
  rw [eR] at other
  rw [←hv] at test
  have before := back pv (by omega) pJ (by omega) old other (pair_join (by omega) (by omega) test)
  rw [eq] at before
  obtain ⟨Z,z⟩ := before
  have rv : V.take 1++Z = R := by rw [List.append_assoc] at z;exact List.append_cancel_left z
  have suffix : H++V.take 1 <+: L := ⟨V.drop 1,by rw [List.append_assoc,List.take_append_drop,hv]⟩
  have yes : FracPower a (H++V.take 1) := ⟨n,(suffix.trans ls).isInfix⟩
  have vanish := (ready.maximal.2 [] (V.take 1) F Z (by simp) rv.symm
    ⟨a,(at_root (D:=withRoots T) rfl ready.pos).mpr ready.root,by simpa using yes⟩).2
  have bad := congrArg List.length vanish
  rw [List.length_take,List.length_nil] at bad
  omega

theorem RecoverArm.no_five (h : RecoverArm T (F++H++R) (F++C) W b)
    (ready : Ready T (withRoots T) F H R a S)
    (sub : C++W <+: (List.replicate n a).flatten)
    (large : 110*a.length < C.length+W.length)
    (hb : Selection.Root T k b) (lt : a.length < b.length)
    (a1 : 10*a.length < W.length)
    (sh : H.length ≤ 94*a.length)
    (back : ∀ {F V J K U : Wd m}, FracPower a V → 8*a.length < V.length →
      FracPower (invRev b) J → 9*b.length ≤ J.length →
      F++V++K ∈ T.Can k → invRev K++(J++U) ∈ T.Can k →
      (∀ c X Y, F++V=X++[c] → J++U=invRev [c]++Y → False) →
      F++V.take (3*a.length+1) <+: T.can k ((F++V++K)++(invRev K++(J++U)))) : False := by
  obtain ⟨K,J,U,old,other,pow,wide,eq⟩ := h
  obtain ⟨L,I,J',c,j,test⟩ := pair_cut C J
  have fis : I++W <:+: C++W := by rw [c,List.append_assoc];exact List.infix_append_right
  have pf : FracPower a (I++W) := ⟨n,fis.trans sub.isInfix⟩
  have pg := Sec72.fracPower_infix pow (show I++W <:+: invRev J++W by
    rw [j,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc];exact List.infix_append_right)
  have cap := near_limit ready.pos ready.root hb lt pf pg
  rw [List.length_append] at cap
  rw [j,List.length_append,FreeGroup.invRev_length] at wide
  rw [c,List.length_append] at large
  have ls : L <+: (List.replicate n a).flatten := (List.prefix_append L I).trans
    ((List.prefix_append _ _).trans (by rw [← c];exact sub))
  obtain ⟨V,hv⟩ := List.prefix_of_prefix_length_le
    (show H <+: (List.replicate n a).flatten from ⟨S,ready.eq⟩) ls (by omega)
  have size := congrArg List.length hv
  rw [List.length_append] at size
  have pv : FracPower a V := ⟨n,(show V <:+: L by rw [←hv];exact List.infix_append_right).trans ls.isInfix⟩
  have pJ : FracPower (invRev b) J' := Sec72.fracPower_infix (fracPower_invRev pow) (by
    rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,j]
    exact List.infix_append_right.trans List.infix_append_right)
  let T₀ := I++W++invRev K
  have eL : F++C++W++invRev K = F++H++V++T₀ := by simp only [T₀,c,←hv,List.append_assoc]
  have eR : K++invRev W++(J++U) = invRev T₀++(J'++U) := by
    simp only [T₀,j,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
  rw [eL,eR] at eq
  rw [eL] at old
  rw [eR] at other
  rw [←hv] at test
  have lower := ready.large
  let H₀ := H.take (H.length-3*a.length)
  let H₁ := H.drop (H.length-3*a.length)
  have split : H₀++H₁=H := List.take_append_drop ..
  have len₁ : H₁.length = 3*a.length := by unfold H₁;rw [List.length_drop];omega
  have len₀ := congrArg List.length split
  rw [List.length_append] at len₀
  have piece : H₁++V <:+ L := by
    refine ⟨H₀,?_⟩
    rw [←List.append_assoc,split,hv]
  have pv' : FracPower a (H₁++V) := ⟨n,piece.isInfix.trans ls.isInfix⟩
  have adj : F++H₀++(H₁++V) = F++H++V := by rw [←List.append_assoc,List.append_assoc F,split]
  have ban := pair_join (F:=F) (U:=U) (by omega) (by omega) test
  rw [←adj] at old ban
  have before := back pv' (by rw [List.length_append];omega) pJ (by omega) old other ban
  rw [adj,show 3*a.length+1=H₁.length+1 by omega,List.take_length_add_append,
    ←List.append_assoc,List.append_assoc F H₀,split] at before
  rw [eq] at before
  obtain ⟨Z,z⟩ := before
  have rv : V.take 1++Z = R := by rw [List.append_assoc] at z;exact List.append_cancel_left z
  have suffix : H++V.take 1 <+: L := ⟨V.drop 1,by rw [List.append_assoc,List.take_append_drop,hv]⟩
  have yes : FracPower a (H++V.take 1) := ⟨n,(suffix.trans ls).isInfix⟩
  have vanish := (ready.maximal.2 [] (V.take 1) F Z (by simp) rv.symm
    ⟨a,(at_root (D:=withRoots T) rfl ready.pos).mpr ready.root,by simpa using yes⟩).2
  have bad := congrArg List.length vanish
  rw [List.length_take,List.length_nil] at bad
  omega

#print axioms RecoverArm.no_five
end Burnside253.Paths.WindowTurn
end

-- Burnside253/NearGate
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {F H R a S X Y C W b P V Q J I : Wd m}

private theorem pay_mark (r : Ready T (withRoots T) F H R a S)
    (ip : I <+: H) (old : X++invRev I++Y ∈ T.Can k)
    (no : ∀ {L R P Q : Wd m}, L++I++R ∈ T.Can k → P++I++Q ∈ T.Can k →
      FreeGroup.mk (L++I++Q) ∉ relN T.Rel k)
    (cls : (setData T (withRoots T)).toTower.cls k F =
      (setData T (withRoots T)).toTower.cls k (X++invRev I)) : False := by
  obtain ⟨J,hJ⟩ := ip
  have left : F++I++(J++R) ∈ T.Can k := by
    have a := r.can
    rw [←hJ] at a
    simpa only [List.append_assoc] using a
  have right : invRev Y++I++invRev X ∈ T.Can k := by
    simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc] using T.invRev_mem_can le_rfl old
  have nz := no left right
  rw [same_kernel (S:=(setData T (withRoots T)).Rel) (fun j hj => (setData_rel_of_le T _ hj).symm)] at nz
  apply nz
  apply (Tower.cls_eq_one_iff (setData T (withRoots T)).toTower _ _).mp
  simp only [Tower.cls_append,cls,Tower.cls_invRev]
  group

set_option maxHeartbeats 1300000 in
theorem ForkPay.near (h : ForkPay T) (mix : Mix T) (lb : 191 ≤ n) :
  ∀ {F H R a S X Y C W b L' d₁ d₂ d₃ e₁ e₂ e₃ R' P V Q : Wd m},
    Ready T (withRoots T) F H R a S →
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 F R (invRev S) L' d₁ d₂ d₃ V e₁ e₂ e₃ R' →
    L'++d₃=X++P → e₃++R'=Q++Y →
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc X (P++V++Q) Y →
    C++W <+: (List.replicate n a).flatten → 115*a.length < C.length+W.length →
    Selection.Root T k b → a.length < b.length → FracPower b W →
    RecoverArm T (F++H++R) (F++C) W b → H.length ≤ 95*a.length →
    P.length+103*a.length ≤ d₂.length+C.length := by
  intro F H R a S X Y C W b L' d₁ d₂ d₃ e₁ e₂ e₃ R' P V Q r cut hp hq hm sub large rb lt fr recov sh
  have cap := near_limit r.pos r.root rb lt (show FracPower a W from
    ⟨n,List.infix_append_right.trans sub.isInfix⟩) fr
  have bound := (r.margins8 mix (by omega) rfl cut hp hq hm).1
  by_contra! bad
  obtain ⟨a₀,h₀,fr₀⟩ := hm.1
  have big := (r.margins rfl cut hp hq hm).2.2.2.2.1
  have eq : d₂++V++(e₁++invRev H) = (List.replicate n (invRev a)).flatten := by
    rw [← List.append_assoc,←cut.hv,← FreeGroup.invRev_append,r.eq,S41.invRev_pow]
  obtain ⟨N,pre,_,_,_⟩ := align r.pos (r.root.inverse le_rfl) ((at_root rfl r.pos).mp h₀)
    eq (by rw [FreeGroup.invRev_length];omega) fr₀
  obtain ⟨Z,hZ⟩ := List.suffix_of_suffix_length_le (List.suffix_append _ _) pre (by omega : d₂.length ≤ P.length)
  obtain ⟨U,hU⟩ := pre
  rw [←hZ,←List.append_assoc] at hU
  let I := invRev Z
  have i0 : I <+: (List.replicate N a).flatten := by
    have e := congrArg invRev (List.append_cancel_right hU)
    rw [FreeGroup.invRev_append,←S41.invRev_pow,FreeGroup.invRev_invRev] at e
    exact ⟨invRev U,e⟩
  have pd := congrArg List.length hZ
  rw [List.length_append] at pd
  have len : I.length=Z.length := FreeGroup.invRev_length
  have ih : I <+: H := S44b.prefix_pow_comparable i0 ⟨S,r.eq⟩
    (by have a := r.large;omega)
  have ip : I <+: (List.replicate n a).flatten := ih.trans ⟨S,r.eq⟩
  rcases h r.root rb lt sub large fr ip (by omega) (by omega) with no|back
  · have corr : Corresponds T (withRoots T) F R S X (P++V++Q) Y :=
      ⟨hm,_,_,_,_,_,_,_,_,_,_,_,cut,hp,hq,rfl⟩
    have old : X++(P++V++Q)++Y ∈ T.Can k := by
      rw [←corr.result];exact T.toTower.can_mem _ le_rfl _
    have eqz : invRev I=Z := FreeGroup.invRev_invRev
    have mark : X++invRev I++(d₂++V++Q++Y) ∈ T.Can k := by
      rw [←hZ] at old
      simpa only [eqz,List.append_assoc] using old
    refine pay_mark r ih mark no ?_
    have ass : (setData T (withRoots T)).toTower.cls k F *
        (setData T (withRoots T)).toTower.cls k d₂ =
        (setData T (withRoots T)).toTower.cls k (X++P) := by
      have et := (setData T (withRoots T)).toTower.triAt_cls (i:=k) cut.triD
      rw [←hp,cut.hL,Tower.cls_append,Tower.cls_append,←et,mul_assoc]
    rw [←hZ,←List.append_assoc,Tower.cls_append] at ass
    rw [eqz]
    exact mul_right_cancel ass
  exact recov.no_high r sub large rb lt (by omega) sh back
#print axioms ForkPay.near
end Burnside253.Paths.WindowTurn
end

-- Burnside253/NearTrace
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! A periodic line filling the short initial overlap has period larger
than the central one. Otherwise its own shift fills the part missing
from the small shift inherited from the long contact. -/
namespace Burnside253.Geometry
open BurnsideOdd
variable {α : Type} {x y z : Line α} {S : Family α}
  {l i w : ℕ}

theorem near_trace (cx : S.current x) (cy : S.current y)
    (xy : x.p < y.p) (yw : Match x y l w)
    (late : 115*x.p < l+w) (early : l < i+103*x.p) (short : i < 2*x.p)
    (nz : x ≠ z) (zi : Match x z 0 i) :
    x.p < z.p := by
  have q := (overlap cx cy (fun e => xy.ne (congrArg Line.p e)) yw)
  have space : y.p < 10*x.p := by
    by_contra! bad
    exact S.exclude cx cy bad l l (fun j hj => yw _ (by omega) (by omega))
  have cap := q.1
  have more := q.2.1
  have low : x.p+z.p > i := lt_of_not_ge (fun h => nz (eq_of_sum zi h))
  by_contra! bad
  have less : z.p < x.p := lt_of_le_of_ne bad (fun e => nz (eq_of_one zi e.symm (by omega)))
  let d := 10*x.p-y.p
  let e := x.p-z.p
  have hd : y.p+d=10*x.p := by unfold d;omega
  have he : z.p+e=x.p := by unfold e;omega
  have part := yw.short_shift 0 hd
  rw [zero_mul,Nat.add_zero] at part
  have pre : ∀ j, 114*x.p ≤ j → j < 113*x.p+i → x.letter (j+e) = x.letter j := by
    intro j lo hi
    let z₀ := j-114*x.p
    have eq : j=z₀+114*x.p := by unfold z₀;omega
    rw [eq,Nat.add_right_comm,periodic_add_mul x.periodic,periodic_add_mul x.periodic]
    rw [←x.periodic z₀,←he,←Nat.add_assoc,Nat.add_right_comm,zi (z₀+e+z.p) (by omega) (by omega),z.periodic]
    exact zi (z₀+e) (by omega) (by omega)
  have imp := x.two_shifts (by omega : 0<d) (by omega : 0<e) part pre (by omega) (by omega) (by omega)
  omega

end Burnside253.Geometry

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)}
  {a b C W I Z c : Wd m}

set_option maxHeartbeats 1000000 in
theorem old_long (lb : 191 ≤ n) (ha : Selection.Root T' (k+1) a)
    (hb : Selection.Root T' (k+1) b) (lt : a.length < b.length)
    (sub : C++W <+: (List.replicate n a).flatten)
    (late : 115*a.length < C.length+W.length) (fr : FracPower b W)
    (ip : I <+: (List.replicate n a).flatten)
    (short : I.length < 2*a.length) (early : C.length < I.length+103*a.length)
    (na : NewFree T a) (old : Z ∈ T.Can k) (hit : ten a <:+: Z)
    (hc : c ∈ roots (withRoots T) n) (fi : FracPower c I) :
    a.length < c.length := by
  let O := (List.replicate n a).flatten
  have one : 1 ≤ n := by omega
  have rc : Selection.Root T k c := (Selection.root_iff one).mp hc
  have le := sub.length_le
  have ip0 := ip.length_le
  obtain ⟨r,x⟩ := (frac_iff ha.prim [] O []).mp (show FracPower a O from ⟨n,List.infix_refl _⟩)
  obtain ⟨L,hL⟩ := sub
  obtain ⟨s,y⟩ := (frac_iff hb.prim C W L).mp fr
  obtain ⟨R,hR⟩ := ip
  obtain ⟨t,z⟩ := (frac_iff rc.prim [] I R).mp fi
  have cx : (nextRoots T' one).family.current (lineOf a ha.prim r) := ⟨_,ha,r,rfl⟩
  have cy : (nextRoots T' one).family.current (lineOf b hb.prim s) := ⟨_,hb,s,rfl⟩
  have nz : lineOf a ha.prim r ≠ lineOf c rc.prim t := by
    intro eq
    rw [eq] at x
    have fi' := (frac_iff rc.prim [] O []).mpr ⟨t,x⟩
    have size := splice_overlap one (D:=withRoots T) rfl na.1 na.2.2 old hit hc
      (show FracPower a O from ⟨n,List.infix_refl _⟩) fi'
    unfold O at size
    rw [length_flatten_replicate] at size
    have := Nat.mul_le_mul_right a.length lb
    omega
  simp only [List.nil_append,List.length_nil,Nat.zero_add,List.append_nil] at x z
  rw [hL] at y
  rw [hR] at z
  rw [List.length_append] at le
  have xy : Match (lineOf a ha.prim r) (lineOf b hb.prim s) C.length W.length := by
    rw [←Nat.add_sub_cancel_left C.length W.length]
    exact x.common y (by omega) le_rfl le le_rfl
  have xz : Match (lineOf a ha.prim r) (lineOf c rc.prim t) 0 I.length := by
    rw [←Nat.sub_zero I.length]
    exact x.common z le_rfl le_rfl ip0 le_rfl
  exact near_trace cx cy lt xy late early short nz xz

#print axioms old_long
end Burnside253.Paths.WindowTurn
end

-- Burnside253/NearCount
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {a b C W I Z c U V : Wd m}

private theorem count_two (limit : Sec72.Bnd c d a) (gap : ¬FracPower c a)
    (fr : FracPower a V) (run : FracPower c V) : V.length < 2*d := by
  obtain ⟨j,h⟩ := fr
  induction j generalizing V with
  | zero =>
    have len := h.length_le
    simp at len
    have := limit.pos
    simp [len];omega
  | succ j ih =>
    rw [List.replicate_succ,List.flatten_cons] at h
    rcases List.infix_append_iff.mp h with left|right|⟨X,Y,rfl,hx,hy⟩
    · have := limit _ left run;omega
    · exact ih run right
    have left := limit _ hx.isInfix (Sec72.fracPower_infix run List.infix_append_left)
    have right : Y <+: a := by
      cases j
      · simp at hy
        simp [hy]
      rw [List.replicate_succ,List.flatten_cons] at hy
      rcases le_total Y.length a.length with le|le
      · exact List.prefix_of_prefix_length_le hy (List.prefix_append _ _) le
      have sub := List.prefix_of_prefix_length_le (List.prefix_append _ _) hy le
      exact False.elim (gap (Sec72.fracPower_infix run (sub.isInfix.trans List.infix_append_right)))
    have z := limit _ right.isInfix (Sec72.fracPower_infix run List.infix_append_right)
    rw [List.length_append];omega

theorem count_first (one : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (hit : ten a <:+: Z)
    (free : Sec72.Free (nextRoots T one).set 10 a)
    (hc : c ∈ roots (withRoots T) n) (fr : FracPower a V) (run : FracPower c V) :
    V.length < 20*c.length := by
  have short := splice_overlap one (D:=withRoots T) rfl ha.1 ha.2.2 old hit hc fr run
  have hc' := hc
  rw [← nextRoots_eq T (withRoots T) one rfl] at hc'
  have small := Sec72.Free.bnd (nextRoots T one).rotate hc' free
  by_contra! long
  have gap : ¬FracPower c a := fun h => by
    have := small _ (List.infix_refl _) h
    omega
  have := count_two small gap fr run
  omega

theorem count_second (one : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (hit : ten a <:+: Z)
    (free : Sec72.Free (nextRoots T one).set 10 a)
    (hb : Primitive b) (fw : FracPower a W) (gw : FracPower b W)
    (long : b.length ≤ W.length) (over : 2*a.length ≤ b.length)
    (hc : c ∈ roots (withRoots T) n) (fr : FracPower b V) (run : FracPower c V) :
    V.length < 40*c.length := by
  obtain ⟨j,h⟩ := S44.rot_pow_prefix (k:=1) hb.length_pos gw (by omega)
  rw [S41.pow_one] at h
  have y := Sec72.fracPower_infix fw h.isInfix
  have gap : ¬FracPower c (b.rotate j) := fun bad => by
    have := splice_overlap one (D:=withRoots T) rfl ha.1 ha.2.2 old hit hc y bad
    rw [List.length_rotate] at this
    omega
  have small : Sec72.Bnd c (20*c.length) (b.rotate j) :=
    fun _ s => count_first one ha old hit free hc (Sec72.fracPower_infix y s)
  obtain ⟨u,hu⟩ := List.IsRotated.symm (show List.IsRotated b (b.rotate j) from ⟨j,rfl⟩)
  have := count_two small gap (S44b.frac_of_rotate u (by rw [hu];exact fr)) run
  omega

theorem count_next (one : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (hit : ten a <:+: Z)
    (quiet : ∀ ⦃c⦄, c ∈ roots (withRoots T) n → ∀ ⦃V⦄, FracPower a V → FracPower c V → V.length < 36*c.length)
    (hb : Primitive b) (fw : FracPower a W) (gw : FracPower b W)
    (long : b.length ≤ W.length) (over : 2*a.length ≤ b.length)
    (hc : c ∈ roots (withRoots T) n) (fr : FracPower b V) (run : FracPower c V) :
    V.length < 72*c.length := by
  obtain ⟨j,h⟩ := S44.rot_pow_prefix (k:=1) hb.length_pos gw (by omega)
  rw [S41.pow_one] at h
  have y := Sec72.fracPower_infix fw h.isInfix
  have gap : ¬FracPower c (b.rotate j) := fun bad => by
    have := splice_overlap one (D:=withRoots T) rfl ha.1 ha.2.2 old hit hc y bad
    rw [List.length_rotate] at this
    omega
  have small : Sec72.Bnd c (36*c.length) (b.rotate j) :=
    fun _ s => quiet hc (Sec72.fracPower_infix y s)
  obtain ⟨u,hu⟩ := List.IsRotated.symm (show List.IsRotated b (b.rotate j) from ⟨j,rfl⟩)
  have := count_two small gap (S44b.frac_of_rotate u (by rw [hu];exact fr)) run
  omega

theorem count_reverse (one : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (hit : ten a <:+: Z)
    (free : Sec72.Free (nextRoots T one).set 10 a)
    (hb : Primitive b) (fw : FracPower a W) (gw : FracPower b W)
    (long : b.length ≤ W.length) (over : 2*a.length ≤ b.length)
    (hc : c ∈ roots (withRoots T) n) (fr : FracPower (invRev b) V) (run : FracPower c V) :
    V.length < 40*c.length := by
  have fr' := fracPower_invRev fr
  rw [FreeGroup.invRev_invRev] at fr'
  have hc' : Selection.Root T k c := (Selection.root_iff one).mp hc
  have hi : invRev c ∈ roots (withRoots T) n := (Selection.root_iff one).mpr (hc'.inverse le_rfl)
  have := count_second one ha old hit free hb fw gw long over hi fr' (fracPower_invRev run)
  rwa [FreeGroup.invRev_length,FreeGroup.invRev_length] at this

#print axioms count_reverse
end Burnside253.Paths.WindowTurn
end

-- Burnside253/TailRotation
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The old splice axiom extends a tenth power by one copy.
This gives all phases in old words. Rotation of the selected list
requires no canonical choice at the new rank. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Burnside253.Step (withRoots)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {a Z : Wd m}

theorem NewFree.rotate (ha : NewFree T a) (hn : 1 ≤ n) (j : ℕ) :
    NewFree T (a.rotate j) := by
  refine ⟨L515.primitive_rotate ha.1 j,S41.cycRed_rotate ha.2.1 j,?_⟩
  intro i hi hit
  obtain ⟨q,eq⟩ := (show List.IsRotated a (a.rotate j) from ⟨j,rfl⟩).symm
  apply ha.2.2 i hi
  by_cases last : i = k+1
  · subst i
    rw [setData_rel_succ] at hit ⊢
    change (List.replicate n (a.rotate j)).flatten ∈ Selection.nextRel T k at hit
    have back := ((Selection.root_iff hn).mp hit).rotate hn le_rfl q
    rw [eq] at back
    exact (Selection.root_iff hn).mpr back
  have shift := (setData T (withRoots T)).ih3_shift i
    (rk_mono (show i ≤ k by omega) le_rfl) _ hit q
  rw [L515.pow_rotate (by simpa using ha.1.length_pos : 0 < (a.rotate j).length),eq] at shift
  exact shift

theorem NewFree.phase_old (ha : NewFree T a) (hn : 1 ≤ n) (old : Z ∈ T.Can k)
    (sub : ten a <:+: Z) (j : ℕ) :
    NewFree T (a.rotate j) ∧ ∃ W ∈ T.Can k, ten (a.rotate j) <:+: W := by
  have fresh : Selection.Fresh T k a := by
    intro i hi
    rw [← setData_rel_of_le T (withRoots T) hi]
    exact ha.2.2 i (by omega)
  obtain ⟨L,R,rfl⟩ := sub
  have longer := T.ih11 k le_rfl a L R L R ha.1 ha.2.1 fresh old old 11 (by decide)
  exact ⟨ha.rotate hn j,_,longer,(rotation_infix a j 10).trans (List.infix_append L _ R)⟩

end Burnside253.Paths.Hub
end

-- Burnside253/ExtraEdge
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Requests at a missing site matter only when the incoming edge leads
to a common site. The actual chosen bit is needed at every missing site. -/
namespace Burnside253.Incoming
open Adaptive Descending
variable {A B : Chain} {n : ℤ} {R : ℕ → ℕ → Prop} {i j : ℕ} {d : Bool}

def EdgePinned (A : Chain) (n : ℤ) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ i, live A i → (∀ j, ¬R i j) → solve A n i = false ∧
    ∀ d, ¬silent A i (!d) → (∃ u, R (next i (!d)) u) →
      ∀ k b, request n (walk A i d) k b = !b

theorem Valid.edge_pinned (h : Valid A n) (hn : 191 ≤ n)
    (two : ∀ i, live A i → (∀ j, ¬R i j) → ¬silent A i false → ¬silent A i true →
      ((∃ l r, (entry A i).F l false r ≤ 46*(entry A i).p) ∨
        (∀ l r, (entry A i).F l false r ≤ 72*(entry A i).p)) ∧
        ∀ a b, (paySite A i true).F a false b < (paySite A i true).F a true b)
    (one : ∀ i, live A i → (∀ j, ¬R i j) → ∀ d, ¬silent A i (!d) →
      (∃ l, (site A i d).F l false false ≤ 67*(entry A i).p) ∨
      ∀ l, (site A i d).F l false false ≤ 71*(entry A i).p)
    (bound : ∀ i, live A i → (∀ j, ¬R i j) → ∀ d l, ((∀ j, ¬R (next i (!d)) j) → l = false) →
      (paySite A i d).F l false false < (paySite A i d).F l true false) :
    EdgePinned A n R := by
  have cheapSmall (i : ℕ) (d l : Bool) {a : ℤ} (cap : a ≤ 71)
      (short : (site A i d).F l false false ≤ a*(entry A i).p) :
      (paySite A i d).F l false false ≤ a*(paySite A i d).p := by
    change _ ≤ a*(site A i d).p
    change _ ≤ a*(site A i d).p at short
    have := mul_le_mul_of_nonneg_right cap (Int.natCast_nonneg (site A i d).p)
    have band := pay_band A i d l false false
    dsimp only at band
    omega
  have actual : ∀ i, live A i → (∀ j, ¬R i j) → solve A n i = false := by
    apply descending (A:=A) (P:=fun i => (∀ j, ¬R i j) → solve A n i = false)
    intro i hi ih miss
    obtain ⟨a,b,best⟩ := h.best hi
    unfold Best at best
    have low (d : Bool) (l : Bool) (allowed : allow A n (solve A n) i (!d) l = true) :
        (paySite A i d).F l false false < (paySite A i d).F l true false := by
      by_cases e : (∀ j, ¬R (next i (!d)) j) → l = false
      · exact bound i hi miss d l e
      push Not at e
      have openSide : ¬silent A i (!d) := by
        intro off
        apply e.2
        simpa [allow,off] using allowed
      have on : live A (next i (!d)) := of_not_not (fun q => openSide (.inl q))
      have small : (entry A (next i (!d))).p ≤ (entry A i).p := by
        by_contra! large
        have eq := ih _ on large e.1
        apply e.2
        simpa [allow,openSide,large,eq] using allowed
      have both : ∃ z, (site A i d).F z false false ≤ 71*(entry A i).p := by
        rcases one i hi miss d openSide with ⟨z,sz⟩|all
        · exact ⟨z,by omega⟩
        exact ⟨l,all l⟩
      obtain ⟨z,sz⟩ := both
      have p := cheap_at h.toGood hi d small l z false false
      have sn := cheapSmall i d z (by decide) sz
      have sum := ((pay_good h.toGood hi d).sum l false false).1
      have lp := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg (paySite A i d).p)
      simp only [atSite,Site.H,Bool.not_false] at sum p
      omega
    have step : (paySite A i true).F a false b < (paySite A i true).F a true b := by
      by_cases ll : silent A i false
      · have ea : a = false := by simpa [allow,ll] using best.left
        rw [ea,pay_flip A i true,pay_flip A i true]
        exact low false b best.right
      by_cases rr : silent A i true
      · have eb : b = false := by simpa [allow,rr] using best.right
        rw [eb]
        exact low true a best.left
      exact (two i hi miss ll rr).2 a b
    have order := best.low a best.left b best.right false
    apply Bool.eq_false_iff.mpr
    intro yes
    rw [yes] at order
    exact step.not_ge order
  intro i hi miss
  refine ⟨actual i hi miss,?_⟩
  intro d inc hit k b
  by_cases out : silent A i d
  · have pass : (atSite A i d).calc.pass n (phase (atSite A i d) k) b false = (b == false) := by
      have other : (atSite A i d).t.p < (atSite A i d).a →
          ∀ l, (atSite A i d).t.F l false false < (atSite A i d).t.F l (!false) false :=
        fun _ a => bound i hi miss d a (fun no => (no _ hit.choose_spec).elim)
      rcases one i hi miss d inc with ⟨l,sl⟩|small
      · exact paid_one (pay_good h.toGood hi d) (cheap_at h.toGood hi d) hn
          (fun _ => ⟨l,cheapSmall i d l (by decide) sl⟩) other k b
      apply paid_column (pay_good h.toGood hi d) k b _ other
      intro _
      have lo := cheapSmall i d false (by decide) (small false)
      have up := cheapSmall i d true (by decide) (small true)
      have := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg (paySite A i d).p)
      rw [sub_mul]
      simp only [atSite]
      omega
    have eq := calc_flat (n:=n) (c:=atSite A i d)
      (fun l z => pay_quiet h.toGood hi out l z false true) (phase (atSite A i d) k) b
    rw [walk_eq hi d,request,ite_eq_left eq,pass]
    cases b <;> rfl
  have both : ¬silent A i false ∧ ¬silent A i true := by
    cases d
    · exact ⟨out,inc⟩
    · exact ⟨inc,out⟩
  obtain ⟨short,all⟩ := two i hi miss both.1 both.2
  rcases short with ⟨l,r,sl⟩|small
  · rw [(h.forced92 hi hn sl all).2]
    cases b <;> rfl
  · rw [(h.forced72 hi (by omega) small).2]
    cases b <;> rfl

theorem Paired.edge_side (h : Paired A B R) (ord : OrderedPairs R) (pin : EdgePinned A n R) (e : R i j)
    (gap : ¬R (next i d) (next j d)) :
    silent A i d ∨ (live A (next i d) ∧ solve A n (next i d) = false ∧
      ∀ k b, request n (walk A (next i d) d) k b = !b) := by
  by_cases on : live A (next i d)
  · by_cases there : ∃ u, R (next i d) u
    · obtain ⟨u,f⟩ := there
      exact .inl (h.silent_gap ord e f gap)
    have s := pin _ on (fun j v => there ⟨j,v⟩)
    by_cases quiet : silent A i d
    · exact .inl quiet
    have back : next (next i d) (!d) = i := by
      have pos := (h.places _ _ e).1.1
      cases d <;> simp [next,Nat.sub_add_cancel pos]
    exact .inr ⟨on,s.1,s.2 d (not_silent_back (h.places _ _ e).1 quiet) ⟨j,by rw [back];exact e⟩⟩
  exact .inl (.inl on)

end Burnside253.Incoming

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State Chain live entry site swap SetB)
open Incoming (readAt linearly relabel relabel_entry relabelEntry)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y}
open Incoming (Together Paired duo switch Pinned Joint)
open Priority
variable {code : Wd m → ℕ}

namespace Contact
variable (c : Contact g f x)
include c

theorem edge_sync (h : Records g A) (hf : Records f B)
    (pin : Pinned (relabel A x) n (MatchSites N M (g.v x) Y))
    (pin' : Incoming.EdgePinned B n (fun j i => MatchSites N M (g.v x) Y i j))
    (inj : Function.Injective code) (odd : n%2 = 1)
    (hs : Selection.UpTo T k) (hk : 0 < k)
    (tg : ∀ i, live A i → (entry A i).tie = g.priority code i)
    (tf : ∀ i, live B i → (entry B i).tie = f.priority code i) :
    Incoming.Sync (relabel A x) B n (MatchSites N M (g.v x) Y) := by
  have pa := c.paired h hf
  refine ⟨pa.places,pa.period,fun _ _ e => pa.table e,fun _ _ e => c.paid h hf e,
    fun _ _ e d => pa.quiet (d:=d) e,
    ?_,fun _ _ e L U ok _ hl _ => c.tie h hf inj odd hs hk tg tf e L U ok hl⟩
  intro i j e d gap
  exact ⟨pa.fixed_side c.order pin e (d:=d) gap,
    pa.flip.edge_side (fun _ _ _ _ a b => (c.order _ _ _ _ a b).symm) pin' e (d:=d) gap⟩


theorem edge_independent (h : Records g A) (hf : Records f B)
    (ga : Incoming.Valid A n) (gb : Incoming.Valid B n)
    (pin : Pinned (relabel A x) n (MatchSites N M (g.v x) Y))
    (pin' : Incoming.EdgePinned B n (fun j i => MatchSites N M (g.v x) Y i j))
    (inj : Function.Injective code) (odd : n%2 = 1)
    (hs : Selection.UpTo T k) (hk : 0 < k)
    (tg : ∀ i, live A i → (entry A i).tie = g.priority code i)
    (tf : ∀ i, live B i → (entry B i).tie = f.priority code i) :
    (g.v (Incoming.solve A n)).w = (f.v (Incoming.solve B n)).w := by
  have same := c.edge_sync h hf pin pin' inj odd hs hk tg tf
  have both : Together (MatchSites N M (g.v x) Y)
      (Incoming.solve (relabel A x) n) (Incoming.solve B n) := by
    refine ⟨fun _ _ e => same.solve_eq (ga.relabel x) gb e,?_,?_⟩
    · intro i active
      by_contra! miss
      have li : live (relabel A x) i := by
        by_contra off
        rw [Incoming.outside off] at active
        contradiction
      rw [(pin i li miss).1] at active
      contradiction
    · intro j active
      by_contra! miss
      have lj : live B j := by
        by_contra off
        rw [Incoming.outside off] at active
        contradiction
      rw [(pin' j lj miss).1] at active
      contradiction
  rw [← (c.after both).1]
  congr 1
  apply g.agree
  intro i hi
  rw [renameBits,ga.relabel_solve x (h.isOn.mpr hi),Descending.swap_swap]

end Contact
end Burnside253.Paths.Track
end

-- Burnside253/ExtraIndependent
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State Chain live entry site silent next)

variable {m n k N M i j t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y} {code : Wd m → ℕ}

theorem Contact.edge_right208 (c : Contact g f x) (mix : PairMix T) (ix : Index (nextRoots T hn) N p O)
    (hf : Records f B) (lb : 191 ≤ n) :
    Incoming.EdgePinned B n (fun j i => MatchSites N M (g.v x) Y i j) := by
  apply hf.force_valid.edge_pinned (by omega)
  · intro j on miss l r
    obtain ⟨short,all⟩ := c.short_both mix ix hf ⟨hf.isOn.mp on,miss⟩ l r
    exact ⟨short,fun u v => hf.paid_low hf.force_valid on lb (all u v)⟩
  · intro j on miss d inc
    exact c.short_row mix ix hf ⟨hf.isOn.mp on,miss⟩ inc
  · intro j on miss d l hl
    have hj : Missing N M (g.v x) Y j := ⟨hf.isOn.mp on,miss⟩
    have no : ¬f.mark (rowBits j d l false) j 85 := by
      apply c.limited_tag ix mix _ hj
      intro i hi
      unfold rowBits
      split
      · next eq => exact hl (show Missing N M (g.v x) Y (next j (!d)) from eq ▸ hi).2
      simp
    have tag := mt (hf.tag_at hj.1 _).mp no
    have pos := hj.1.1
    have low := hf.paid_low hf.force_valid on lb (Bool.eq_false_iff.mpr tag)
    cases d
    · rw [Incoming.pay_flip B j false,Incoming.pay_flip B j false]
      simpa [rowBits,next,show j ≠ j-1 by omega,show j+1 ≠ j-1 by omega,
        show j-1 ≠ j+1 by omega] using low
    · simpa [rowBits,next,show j ≠ j-1 by omega,show j+1 ≠ j-1 by omega,
        show j-1 ≠ j+1 by omega] using low

theorem Records.independent208 (h : Records g A) (mix : PairMix T) (hf : Records f B)
    (lb : 191 ≤ n) (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q Y)
    (word : (g.v x).w = Y.w)
    (inj : Function.Injective code) (odd : n%2 = 1)
    (hs : Selection.UpTo T k) (hk : 0 < k)
    (tg : ∀ i, live A i → (entry A i).tie = g.priority code i)
    (tf : ∀ i, live B i → (entry B i).tie = f.priority code i) :
    (g.v (Incoming.solve A n)).w = (f.v (Incoming.solve B n)).w := by
  have c : Contact g f x := ⟨word⟩
  exact c.edge_independent h hf h.force_valid hf.force_valid (c.pin_left208 h h.force_valid iy mix (by omega))
    (c.edge_right208 mix ix hf lb) inj odd hs hk tg tf

#print axioms Records.independent208
end Burnside253.Paths.Track
end

-- Burnside253/HubComputed
section
-- SPDX-License-Identifier: GPL-3.0-only







/-! The rule on the actual ordered list of all marks. Its witness
remembers the cube, complete indexing and the independently computed
priority at each site. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows
open Track
open Descending (Chain State live entry)
open Burnside253.Step (withRoots)
variable {m n k N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X Y Z : Wd m}
    {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ}

class Stable (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop where
  mix : PairMix T
  lb : 191 ≤ n
  ho : n % 2 = 1
  hs : Selection.UpTo T k
  hk : 0 < k

inductive Computed (T : TowerFull m n 10 0 (k : ℕ∞)) : Wd m → Wd m → Prop
  | make {N : ℕ} {p : ℕ → ℕ} {O : Config m} {hn : 1 ≤ n} {A : Chain}
      (g : Cube T (withRoots T) hn N p O)
      (ix : Index (nextRoots T hn) N p O) (h : Records g A)
      (tg : ∀ i, live A i → (entry A i).tie = g.priority listCode i) :
      Computed T O.w (g.v (Incoming.solve A n)).w

namespace Computed

theorem exists_of_index (v : Valid T hn N p ∅ O) (ix : Index (nextRoots T hn) N p O) :
    ∃ Z, Computed T O.w Z := by
  let g := Cube.make (rules (D:=withRoots T) rfl) v
  obtain ⟨_,h,tg⟩ := g.frames ix (g.priority listCode)
  exact ⟨_,.make g ix h tg⟩

theorem exists_of_band {q : ℕ} (hn : q+144 ≤ n) (hx : Strip T (withRoots T) q X) :
    ∃ Z, Computed T X Z := by
  obtain ⟨N,p,O,rfl,v,_,ix⟩ := Track.initial_band (by omega) rfl hx
  refine exists_of_index (valid_empty (by omega) v.toOrdered v.can (fun _ hi => ix.rich45 hi) ix.safe ?_) ix
  intro j hj _
  obtain ⟨u,hu,per,st⟩ := (ix.rich45 hj).hit
  have fit : Fits (nextRoots T (by omega)).set (n+q) O.w := by
    rw [nextRoots_eq T (withRoots T) (by omega) rfl]
    exact hx.2
  have w := Marks.mark_fit fit hu
  rw [per,Nat.add_mul] at w
  have h := Nat.mul_le_mul_right (p j) hn
  rw [Nat.add_mul] at h
  rw [st];dsimp only
  omega

theorem input (c : Computed T X Z) (lb : 144 ≤ n) :
    Flexible T (Nat.le_trans (by decide : 1 ≤ 144) lb) X := by
  obtain ⟨g,ix,_,_⟩ := c
  have v := g.valid zero
  rw [g.start,active_zero] at v
  refine ⟨v.can,?_⟩
  intro q I bar big
  obtain ⟨u,hit,pu,su⟩ := bar.hit big
  obtain ⟨t,ht,st,_⟩ := ix.locate hit (.inl (by
    rw [Anchors.Full,pu]
    change I = Square.span u at su
    rw [←su]
    exact Marked.of_long bar (by omega)))
  obtain ⟨rfl,rfl⟩ := bar.inject (v.bar _ ht) (by rw [su]; exact st.symm)
  exact v.origin rfl t ht

theorem domain (lb : 144 ≤ n) : (∃ Z, Computed T X Z) ↔ Flexible T (Nat.le_trans (by decide : 1 ≤ 144) lb) X := by
  refine ⟨fun ⟨_,c⟩ => c.input lb,?_⟩
  intro hx
  obtain ⟨_,_,_,rfl,v,ix⟩ := initial_flexible lb hx
  exact exists_of_index v ix

theorem of_strip (lb : 144 ≤ n) (s : Strip T (withRoots T) (n-144) X) :
    ∃ Z, Computed T X Z :=
  (domain lb).mpr (Flexible.of_strip lb s)

theorem functional [st : Stable T] {X' : Wd m} (c : Computed T X Y) (d : Computed T X' Z)
    (word : X = X') : Y = Z := by
  obtain ⟨g,ix,h,tg⟩ := c
  obtain ⟨f,iy,h',tf⟩ := d
  exact h.independent208 (x:=zero) st.mix h' st.lb ix iy (by rw [g.start,word])
    listCode_injective st.ho st.hs st.hk tg tf

#print axioms functional
end Computed
end Burnside253.Paths.Hub
end

-- Burnside253/Lower227Meet
section
-- SPDX-License-Identifier: GPL-3.0-only







/-! # A common representative for long paths with a common source

Take a refined cube at the source and solve it with arbitrary priorities.
Viewed from any vertex, all bits changed by this solution have width at
least 52. They are therefore present in the complete ordinary indexing
of that vertex, whenever this indexing admits an ordinary cube. The
common solution belongs to strip 44, so it too admits an ordinary cube.
This circumvents the missing 71-period reserve at strip 83 for n=227. -/

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (Chain State live entry site swap)
variable {m n k N M i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x z : State} {A : Chain}
    {g : Cube227 T D hn N p O}

section
variable {j : ℕ}
theorem Cube227.mark_slide (g : Cube227 T D hn N p O) (hi : On N i) (x : State)
    (near : i+1 = j ∨ j+1 = i) (v : Bool) {a : ℕ} (big : 45 ≤ a)
    (h : g.mark (Function.update x j v) i (a+20)) : g.mark x i a := by
  by_cases hj : On N j
  swap
  · have eq : g.v (Function.update x j v) = g.v x := by
      apply g.agree
      intro u hu
      exact Function.update_of_ne (by rintro rfl;contradiction) ..
    unfold mark at h ⊢
    rw [eq] at h
    exact Marked.weaken h
  have e := g.pair hj x
  have old := (g.valid (Function.update x j false)).toOrdered
  have now := (g.valid (Function.update x j true)).toOrdered
  have move :
      (g.mark (Function.update x j false) i (a+20) → g.mark (Function.update x j true) i a) ∧
      (g.mark (Function.update x j true) i (a+20) → g.mark (Function.update x j false) i a) := by
    rcases near with right|left
    · exact Marked.slide_front e.side g.rules.selected (old.bar _ hi) (now.bar _ hi)
        (old.lt _ _ hi hj (by omega)) (now.lt _ _ hi hj (by omega))
        (e.left _ hi (by omega)) big (by unfold cost;split <;> omega)
    · exact Marked.slide_back e.side g.rules.selected (old.bar _ hi) (now.bar _ hi)
        (old.lt _ _ hj hi (by omega)) (now.lt _ _ hj hi (by omega))
        (e.right _ hi (by omega)) big (by unfold cost;split <;> omega)
  have base : g.mark (Function.update x j (x j)) i a := by
    cases v <;> cases x j <;> first | exact move.1 h | exact move.2 h | exact Marked.weaken h
  rwa [Function.update_eq_self] at base

theorem Records227.untagged (h : Records227 g A) (hi : On N i) {x : State} (missing : ¬g.mark x i 45)
    (l r : Bool) : (entry A i).tag l (x i) r = false := by
  let y := Function.update x (i+1) r
  let z := Function.update y (i-1) l
  have hi' := hi.1
  have tag := h.tag_at hi z
  have left : z (i-1) = l := by simp [z]
  have right : z (i+1) = r := by simp [z,y,show i+1 ≠ i-1 by omega]
  have center : z i = x i := by simp [z,y,show i ≠ i-1 by omega]
  rw [left,right,center] at tag
  rw [Bool.eq_false_iff,Ne,tag]
  intro first
  have mid : g.mark y i 65 := g.mark_slide hi y (j:=i-1) (.inr (by omega)) l (by decide) first
  exact missing (g.mark_slide hi x (j:=i+1) (.inl rfl) r (by decide) mid)

end

section
variable {j H : ℕ}
namespace Cube227
variable (g : Cube227 T D hn N p O)

theorem blocked_bound (mix : PairMix T) (hi : On N i)
    (left : j < i → Cut49.BlocksLeft (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i))
    (right : i < j → Cut49.BlocksRight (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i))
    (ne : i ≠ j) (b : Bool) : g.w (Function.update x j b) i ≤ g.w x i := by
  by_cases hj : On N j
  swap
  · have eq : g.v (Function.update x j b) = g.v x := g.agree fun t ht =>
      Function.update_of_ne (by rintro rfl; contradiction) ..
    unfold w;rw [eq]
  let y := Function.update x j b
  have step : Step T D hn N p j (g.v x) (g.v y) ∨
      Step T D hn N p j (g.v y) (g.v x) ∨ y = x := by
    have e := g.pair hj x
    unfold y
    cases bit : x j <;> cases b
    · exact .inr (.inr (by rw [←bit, Function.update_eq_self]))
    · rw [←bit,Function.update_eq_self] at e; exact .inl e
    · rw [←bit,Function.update_eq_self] at e; exact .inr (.inl e)
    · exact .inr (.inr (by rw [←bit, Function.update_eq_self]))
  change g.w y _ ≤ _
  rcases step with e|e|eq
  · rcases lt_or_gt_of_ne ne with lt|gt
    · exact (right lt).maximal mix g.rules.selected (.inl e.side) ((g.valid x).bar _ hi)
        ((g.valid y).bar _ hi) ((g.valid x).lt _ _ hi hj lt) ((g.valid y).lt _ _ hi hj lt)
        (.inl (e.left _ hi lt))
    exact (left gt).maximal mix g.rules.selected (.inl e.side) ((g.valid x).bar _ hi)
      ((g.valid y).bar _ hi) ((g.valid x).lt _ _ hj hi gt) ((g.valid y).lt _ _ hj hi gt)
      (.inl (e.right _ hi gt))
  · rcases lt_or_gt_of_ne ne with lt|gt
    · exact (right lt).maximal mix g.rules.selected (.inr e.side) ((g.valid x).bar _ hi)
        ((g.valid y).bar _ hi) ((g.valid x).lt _ _ hi hj lt) ((g.valid y).lt _ _ hi hj lt)
        (.inr (e.left _ hi lt))
    exact (left gt).maximal mix g.rules.selected (.inr e.side) ((g.valid x).bar _ hi)
      ((g.valid y).bar _ hi) ((g.valid x).lt _ _ hj hi gt) ((g.valid y).lt _ _ hj hi gt)
      (.inr (e.right _ hi gt))
  rw [eq]


theorem change_one (hi : On N i) (ne : i ≠ j) (x : State) (b : Bool) :
    g.w (Function.update x j b) i ≤ g.w x i + 21*p i := by
  by_cases hj : On N j
  swap
  · have eq : g.v (Function.update x j b) = g.v x := g.agree fun t ht =>
      Function.update_of_ne (by rintro rfl; contradiction) ..
    unfold w; rw [eq];omega
  have e := g.pair hj x
  have bound : g.w (Function.update x j false) i ≤ g.w (Function.update x j true) i + 21*p i ∧
      g.w (Function.update x j true) i ≤ g.w (Function.update x j false) i + 21*p i := by
    unfold w
    rcases lt_or_gt_of_ne ne with before|after
    · have f := e.left i hi before
      have a := f.gain
      have l := f.loss
      unfold cost at a l
      split at a <;> split at l <;> omega
    · have f := e.right i hi after
      have a := Front.gain f
      have l := Front.loss f
      simp only [cost,Square.Span.width_reflect] at a l
      split at a <;> split at l <;> omega
  cases bit : x j <;> cases b <;> rw [← bit,Function.update_eq_self] at bound <;>
    try rw [← bit,Function.update_eq_self]
  all_goals omega

theorem blocked_row (mix : PairMix T) (hi : On N i)
    (small : g.w x i < 51*p i)
    (block : Cut49.BlocksLeft (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i) ∨
             Cut49.BlocksRight (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i))
    (y : State) (same : y i = x i) : g.w y i < 72*p i := by
  have pos := hi.1
  rcases block with left|right
  · let z := Function.update x (i-1) (y (i-1))
    have bound : g.w z i ≤ g.w x i :=
      g.blocked_bound mix hi (fun _ => left) (fun bad => by omega) (by omega) _
    have rest := g.change_one hi (by omega : i ≠ i+1) z (y (i+1))
    have eq : g.w (Function.update z (i+1) (y (i+1))) i = g.w y i := by
      rw [g.reduce hi _,g.reduce hi y]
      simp only [z,Function.update_self,Function.update_of_ne (show i-1 ≠ i+1 by omega),
        Function.update_of_ne (show i ≠ i+1 by omega),Function.update_of_ne (show i ≠ i-1 by omega),same]
    omega
  · let z := Function.update x (i+1) (y (i+1))
    have bound : g.w z i ≤ g.w x i :=
      g.blocked_bound mix hi (fun bad => by omega) (fun _ => right) (by omega) _
    have rest := g.change_one hi (by omega : i ≠ i-1) z (y (i-1))
    have eq : g.w (Function.update z (i-1) (y (i-1))) i = g.w y i := by
      rw [g.reduce hi _,g.reduce hi y]
      simp only [z,Function.update_self,Function.update_of_ne (show i+1 ≠ i-1 by omega),
        Function.update_of_ne (show i ≠ i+1 by omega),Function.update_of_ne (show i ≠ i-1 by omega),same]
    omega

theorem dropped_row (mix : PairMix T) (hi : On N i)
    (f : Cube T D hn H q Y) (iy : Index (nextRoots T hn) H q Y) (word : (g.v x).w = Y.w)
    (avoid : ∀ j, On H j → (Y.s j).start ≠ ((g.v x).s i).start)
    (mark : Marked (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i) 45)
    (y : State) (same : y i = x i) : g.w y i < 72*p i := by
  have ord := (f.valid zero).toOrdered
  rw [f.start] at ord
  obtain ⟨j,gap⟩ := ord.gap avoid
  rw [word] at mark
  obtain ⟨small,heavy⟩ := Cut49.omitted iy gap mark
  rw [← word] at heavy
  exact g.blocked_row mix hi small heavy y same

end Cube227
end

theorem Cube227.lift (g : Cube227 T D hn N p O) (f : Cube T D hn M q Y)
    (iy : Index (nextRoots T hn) M q Y) (word : (g.v x).w = Y.w)
    (support : ∀ i, On N i → x i ≠ z i → ∃ j, MatchSites M N Y (g.v x) j i) :
    ∃ b, (f.v b).w = (g.v z).w := by
  let a := renameBits x z
  have marked (i) (hi : On N i) (active : a i = true) :
      ∃ j, MatchSites M N Y (g.v x) j i := by
    have diff : x i ≠ z i := by
      intro he
      simp only [a,renameBits,he] at active
      cases e : z i <;> simp [swap,e] at active
    exact support i hi diff
  obtain ⟨b,ba⟩ := MatchBits.of_right (g.valid x).toOrdered marked
  have ab : MatchBits N M (g.v x) Y a b :=
    ⟨fun _ _ e => (ba.1 _ _ e.symm).symm,
      fun _ hi e => (ba.2.2 _ hi e).imp fun _ h => h.symm,
      fun _ hj e => (ba.2.1 _ hj e).imp fun _ h => h.symm⟩
  have e := (g.relate_zero f.corner word ab).1
  have ez : renameBits x a = z := by funext i; exact Descending.swap_swap _ _
  rw [ez] at e
  exact ⟨b,e.symm⟩

theorem Records227.lift_solve (mix : PairMix T) (h : Records227 g A) (f : Cube T D hn M q Y)
    (iy : Index (nextRoots T hn) M q Y) (word : (g.v x).w = Y.w)
    (valid : Incoming.Valid A n) (lb : 191 ≤ n) :
    ∃ b, (f.v b).w = (g.v (Incoming.solve A n)).w := by
  apply g.lift f iy word
  intro i hi diff
  have on := h.isOn.mpr hi
  by_contra! missing
  by_cases no : g.mark x i 45
  · have short (l r : Bool) : (entry A i).F l (x i) r ≤ 72*(entry A i).p := by
      rw [h.reading _ on,h.period _ on]
      have lt := g.dropped_row mix hi f iy word
        (fun j hj eq => missing j ⟨hj,hi,eq⟩) no (Cube.patch i l (x i) r)
        (by simp [Cube.patch])
      exact_mod_cast lt.le
    exact diff (valid.forced72 on (by omega) short).1.symm
  have lt : g.w x i < 46*p i := lt_of_not_ge (fun h => no (Marked.of_long ((g.valid x).bar _ hi) h))
  have short : Sweep.len A x i < 46*(entry A i).p := by
    rw [h.length_at on,h.period _ on]
    exact_mod_cast lt
  exact diff (valid.forced92 on (by omega) (l:=x (i-1)) (s:=x i) (b:=x (i+1)) short.le
    (fun a r => h.paid_low valid on (by omega) (h.untagged hi no a r))).1.symm

end Burnside253.Paths.Track

namespace Burnside253.Paths.Hub.Computed
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Burnside253.Step (withRoots)
open Track
open Descending (State Chain)
variable {m n k N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X Y Z W U V : Wd m}
    {O : Config m} {p : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {A : Chain}
    {g : Cube227 T (withRoots T) hn N p O}

/-- The priority output at a vertex agrees with the priority output at
the arbitrary-tie solution of the surrounding refined cube. -/
theorem via_lift [st : Stable T] (lb : 191 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k)
    (h : Records227 g A) (valid : Incoming.Valid A n)
    (c : Computed T U Z) (e : (g.v x).w = U)
    (d : Computed T V W) (v : (g.v (Incoming.solve A n)).w = V) : Z = W := by
  obtain ⟨f,iy,hf,tf⟩ := c
  obtain ⟨b,eb⟩ := h.lift_solve st.mix f iy e valid (by omega)
  obtain ⟨a,ia,ha,ta⟩ := d
  exact hf.independent208 st.mix ha lb iy ia (eb.trans v) listCode_injective ho hs hk tf ta

#print axioms via_lift
end Burnside253.Paths.Hub.Computed
end

-- Burnside253/HubPriorityGoal
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A fixed new language described directly by the computation on
words. The remaining local conditions no longer quantify over sections. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Track
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X Y Z W U V : Wd m}

namespace Decided

/-- The language itself has no choice parameters. -/
def fixedWords (T : TowerFull m n 10 0 (k : ℕ∞)) : Set (Wd m) :=
  {X | Computed T X X}

end Decided
end Burnside253.Paths.Hub
end

-- Burnside253/MirrorInit
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows
open Burnside253.Step (withRoots)
open Descending (Chain live entry)
variable {m n k N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ}

theorem initial_any (lb : 144 ≤ n) (hx : Flexible T hn O.w)
    (ix : Index (nextRoots T hn) N p O) (ord : Ordered (nextRoots T hn) N p O) :
    Valid T hn N p ∅ O := by
  have low (i) (hi : On N i) := ix.width_lower hi
  have qualify (i : ℕ) (hi : On N i) : Qualified T hn O.w (p i) (O.s i) :=
    hx.qualified lb ix ord i hi
  refine ⟨ord,hx.1,fun j hj => le_trans (low j hj) (Nat.le_add_right _ _),
    by simp,?_,?_,hx.future lb ix ord,fun _ => qualify,?_⟩
  · intro i hi _
    exact le_trans (qualify i hi).upper (Nat.le_add_right _ _)
  · intro i hi _ long
    exact le_trans ((qualify i hi).long long) (Nat.le_add_right _ _)
  · constructor
    · intro i hi
      simpa [debt] using low i hi
    · intro i hi _
      by_cases std : (O.s i).width + 72*p i ≤ n*p i
      · omega
      have sm := (qualify i hi).small ix ord hi std
      have := (qualify i hi).upper
      unfold allowance
      rw [ite_eq_left sm]
      omega
    · exact fun j hj => ord.start_room hj (ix.rich45 hj) (ix.safe j hj)
    · intro i hi _ F ord'
      exact (ord.start_stamp hi (ix.rich45 hi) (ix.safe i hi)).reroot (ord'.bar i hi)
    · simp


theorem Cube.reversed_chart (g : Cube T (withRoots T) hn N p O)
    (ix : Index (nextRoots T hn) N p O) (lb : 144 ≤ n) :
    ∃ (q : ℕ → ℕ) (Y : Config m) (B : Chain) (f : Cube T (withRoots T) hn N q Y),
      Reflected N p q O Y ∧ Index (nextRoots T hn) N q Y ∧ Records f B ∧
      ∀ i, live B i → (entry B i).tie = f.priority Hub.listCode i := by
  obtain ⟨q,Y,base,iy,ord⟩ := ix.mirrored
  obtain ⟨A,h,tg⟩ := g.frames ix (g.priority Hub.listCode)
  have fl := ((Hub.Computed.make g ix h tg).input lb).inv
  rw [←base.word] at fl
  let f := Cube.make (Track.rules (D:=withRoots T) rfl) (initial_any lb fl iy ord)
  obtain ⟨B,hf,tf⟩ := f.frames iy (f.priority Hub.listCode)
  exact ⟨q,Y,B,f,base,iy,hf,tf⟩

#print axioms Cube.reversed_chart
end Burnside253.Paths.Track
end

-- Burnside253/HubZero
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The fixed point test for a list has no recursive calls to the
decisions at larger neighbours. Their bits are simply set to false.
Ordinary requests at smaller or equal neighbours still explore a ray. -/
namespace Burnside253.Incoming
open Descending
open Paths (zero)
variable {A B : Chain} {n : ℤ} {i j : ℕ}

def ZeroTest (A : Chain) (n : ℤ) : Prop := ∀ i, live A i → step A n zero i = false

theorem zero_iff : solve A n = zero ↔ ZeroTest A n := by
  constructor
  · intro e i _
    rw [← e,← solve_eq,e]
    rfl
  · intro h
    symm
    apply unique
    intro i
    by_cases hi : live A i
    · exact (h _ hi).symm
    simp [step,hi,zero]

theorem allow_zero (A : Chain) (n : ℤ) (i : ℕ) (d b : Bool) :
    allow A n zero i d b =
      if silent A i d then !b else
      if (entry A i).p < (entry A (next i d)).p then !b else
        request n (walk A (next i d) d) 0 b := by
  cases b <;> rfl

/-- Comparison at a single head uses the allowed sets computed with
zero data. Priorities need only coincide for the two actual sets. -/
structure EqualHead (A B : Chain) (n : ℤ) (i j : ℕ) : Prop where
  liveL : live A i
  liveR : live B j
  allow : ∀ d, Incoming.allow A n zero i d = Incoming.allow B n zero j d
  lengths : (entry A i).F = (entry B j).F
  paid : (paySite A i true).F = (paySite B j true).F
  tie : (entry A i).tie (Incoming.allow A n zero i false) (Incoming.allow A n zero i true) =
    (entry B j).tie (Incoming.allow B n zero j false) (Incoming.allow B n zero j true)

theorem EqualHead.same (e : EqualHead A B n i j) :
    step A n zero i = step B n zero j := by
  have t := e.tie
  rw [e.allow,e.allow] at t
  simp only [step,e.liveL,e.liveR,↓reduceIte,e.allow,t,basis,pick,optimal,site,e.lengths,e.paid]

theorem ZeroTest.transfer (h : ZeroTest A n)
    (matchesHead : ∀ j, live B j → ∃ i, EqualHead A B n i j) : ZeroTest B n := by
  intro j hj
  obtain ⟨i,e⟩ := matchesHead j hj
  exact e.same.symm.trans (h i e.liveL)

end Burnside253.Incoming
end
