module
public import Stage04
public import Stage06
public import Stage08
public import Stage12
public import Stage14

@[expose] public section

-- Burnside253/Relate
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Matching sites in two independently indexed configurations. No
completeness of either list of current images is assumed. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State swap)
open Square (Bar Span)
variable {m n k i j i' j' N M : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B A' B' O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x y a b : State}
    {F : Roots (Fin m × Bool)}

def MatchSites (N M : ℕ) (A B : Config m) (i j : ℕ) : Prop :=
  On N i ∧ On M j ∧ (A.s i).start = (B.s j).start

namespace MatchSites
variable (h : MatchSites N M A B i j)

theorem symm : MatchSites N M A B i j → MatchSites M N B A j i :=
  fun u => ⟨u.2.1,u.1,u.2.2.symm⟩

include h

theorem span_period (oa : Ordered F N p A) (ob : Ordered F M q B) (word : A.w = B.w) :
    A.s i = B.s j ∧ p i = q j := by
  have bar := oa.bar i h.1
  rw [word] at bar
  exact bar.inject (ob.bar j h.2.1) h.2.2

theorem span (oa : Ordered F N p A) (ob : Ordered F M q B) (word : A.w = B.w) :
    A.s i = B.s j := (h.span_period oa ob word).1

theorem width (oa : Ordered F N p A) (ob : Ordered F M q B) (word : A.w = B.w) :
    (A.s i).width = (B.s j).width := congrArg Span.width (h.span oa ob word)

theorem period (oa : Ordered F N p A) (ob : Ordered F M q B) (word : A.w = B.w) :
    p i = q j := (h.span_period oa ob word).2

theorem lt (h' : MatchSites N M A B i' j') (oa : Ordered F N p A) (ob : Ordered F M q B) :
    i < i' ↔ j < j' := by
  constructor
  · intro le
    have w := oa.lt _ _ h.1 h'.1 le
    rw [h.2.2,h'.2.2] at w
    rcases lt_trichotomy j j' with u|rfl|v
    · exact u
    · exact (lt_irrefl _ w).elim
    · exact (w.not_ge (ob.lt _ _ h'.2.1 h.2.1 v).le).elim
  · intro le
    have w := ob.lt _ _ h.2.1 h'.2.1 le
    rw [← h.2.2,← h'.2.2] at w
    rcases lt_trichotomy i i' with u|rfl|v
    · exact u
    · exact (lt_irrefl _ w).elim
    · exact (w.not_ge (oa.lt _ _ h'.1 h.1 v).le).elim

theorem eq_iff (h' : MatchSites N M A B i' j') (oa : Ordered F N p A) (ob : Ordered F M q B) :
    i = i' ↔ j = j' := by
  have := h.lt h' oa ob
  have := h'.lt h oa ob
  omega

theorem right_unique (h' : MatchSites N M A B i j') (ob : Ordered F M q B) : j = j' := by
  have eq := h.2.2.symm.trans h'.2.2
  rcases lt_trichotomy j j' with lo|e|hi
  · exact ((ob.lt _ _ h.2.1 h'.2.1 lo).ne eq).elim
  · exact e
  · exact ((ob.lt _ _ h'.2.1 h.2.1 hi).ne eq.symm).elim

theorem left_unique (h' : MatchSites N M A B i' j) (oa : Ordered F N p A) : i = i' :=
  h.symm.right_unique h'.symm oa

end MatchSites

/-- The bit masks coincide on matched sites and are supported only on
these sites. Outside the two lists their values are irrelevant. -/
def MatchBits (N M : ℕ) (A B : Config m) (a b : State) : Prop :=
  (∀ i j, MatchSites N M A B i j → a i = b j) ∧
  (∀ i, On N i → a i = true → ∃ j, MatchSites N M A B i j) ∧
  (∀ j, On M j → b j = true → ∃ i, MatchSites N M A B i j)

theorem MatchBits.clear (bits : MatchBits N M A B a b)
    (site : MatchSites N M A B i j) (oa : Ordered F N p A) (ob : Ordered F M q B) :
    MatchBits N M A B (Function.update a i false) (Function.update b j false) := by
  refine ⟨?_,?_,?_⟩
  · intro u v h
    by_cases e : u = i
    · rw [e,(h.eq_iff site oa ob).mp e,Function.update_self,Function.update_self]
    · rw [Function.update_of_ne e,Function.update_of_ne (mt (h.eq_iff site oa ob).mpr e)]
      exact bits.1 _ _ h
  · intro u hu eq
    by_cases e : u = i
    · simp [e] at eq
    · rw [Function.update_of_ne e] at eq
      exact bits.2.1 u hu eq
  · intro v hv eq
    by_cases e : v = j
    · simp [e] at eq
    · rw [Function.update_of_ne e] at eq
      exact bits.2.2 v hv eq


/-- Injectivity of a turn keeping the marked image, needed only when
both coordinate charts traverse the same edge backwards. -/
def ReturnUnique (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) : Prop :=
  ∀ {U V W : Wd m} {r : ℕ} {I J K : Span},
    Square.Side T D r V U J I → Square.Side T D r W U K I → V = W ∧ J = K

private structure Switched (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (N : ℕ) (p : ℕ → ℕ) (i : ℕ) (b : Bool) (A B : Config m) : Prop where
  center : if b then Square.Side T D (p i) B.w A.w (B.s i) (A.s i)
    else Square.Side T D (p i) A.w B.w (A.s i) (B.s i)
  left : ∀ t, On N t → t < i → (A.s t).start = (B.s t).start
  right : ∀ t, On N t → i < t → A.w.length - (A.s t).stop = B.w.length - (B.s t).stop

private theorem Cube.switched (g : Cube T D hn N p O) (hi : On N i) (bit : a i = true) :
    Switched T D N p i (x i) (g.v (renameBits x (Function.update a i false)))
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

private theorem Switched.pair {u v : Bool} (l : Switched T D N p i u A A')
    (r : Switched T D M q j v B B') (h : MatchSites N M A B i j)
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

namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D hn M q Y)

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

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/RelateReverse
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Two forward turns can have the same marked image only if their
sources and source intervals agree. This does not assume that the image
is short enough for another forward turn. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Span Bar)
variable {m n k p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {U V W L R S L' R' S' P Q P' Q' a b K : Wd m} {I : Span}
    {F : Roots (Fin m × Bool)}

namespace Transport

/-- Read the same interval with the anchor at either end. -/
private theorem overlap_anchors {A B : Wd m} (bar : Bar F W p I)
    (h : W = P++A++Q) (g : W = P'++B++Q')
    (la : A.length = 10*p) (lb : B.length = 10*p)
    (lo : I.start ≤ P.length) (hi : P'.length+10*p ≤ I.stop) (le : P.length ≤ P'.length) :
    ∃ H, P++H = P' ∧ H++B = A++H := by
  have hp : P <+: W := ⟨A++Q,by rw [h,List.append_assoc]⟩
  have hp' : P' <+: W := ⟨B++Q',by rw [g,List.append_assoc]⟩
  obtain ⟨H,rfl⟩ := List.prefix_of_prefix_length_le hp hp' le
  obtain ⟨_,x,_,rfl,run⟩ := bar
  rw [List.length_append] at hi
  rw [List.append_assoc P H B] at g
  refine ⟨H,rfl,List.ext_getElem? (fun i => ?_)⟩
  by_cases atEnd : (H++B).length ≤ i
  · rw [List.getElem?_eq_none atEnd,List.getElem?_eq_none]
    rw [List.length_append] at atEnd ⊢
    omega
  rw [← at_middle P (H++B) Q' (lt_of_not_ge atEnd),← g]
  by_cases small : i < A.length
  · rw [h,at_middle P A Q small,List.getElem?_append_left small]
  rw [List.getElem?_append_right (le_of_not_gt small)]
  rw [List.length_append] at atEnd
  have j : i-A.length < H.length := by omega
  have w : W = P++H++(B++Q') := by rw [g];simp only [List.append_assoc]
  rw [← at_middle P H (B++Q') j,← w,run.at_pos _ (by omega) (by omega),
    run.at_pos _ (by omega) (by omega)]
  rw [show P.length+i = P.length+(i-A.length)+10*x.p by omega,periodic_add_mul x.periodic]

/-- Sliding past ten copies implies sliding past arbitrarily many
blocks. In particular the connecting word is itself a phase prefix. -/
private theorem extend_slide (hb : 0 < b.length) (move : K++ten a = ten b++K) (n : ℕ) :
    ∃ q, 10 ≤ q ∧ K++(List.replicate n a).flatten <+: (List.replicate q b).flatten := by
  have many (j : ℕ) :
      K++(List.replicate (j*10) a).flatten = (List.replicate (j*10) b).flatten++K := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul,flatten_replicate_add,flatten_replicate_add,← List.append_assoc,
        ih,List.append_assoc]
      change _ ++ (K++ten a) = _ ++ ten b ++ K
      rw [move,List.append_assoc]
  let t := (K.length+n+1)*10
  have eq : K++(List.replicate t a).flatten = (List.replicate t b).flatten++K := many _
  have pre : K <+: (List.replicate t b).flatten := by
    apply List.prefix_of_prefix_length_le (List.prefix_append K (List.replicate t a).flatten)
    · rw [eq];exact List.prefix_append _ _
    rw [length_flatten_replicate]
    have := Nat.mul_le_mul_left t hb
    unfold t at *
    omega
  obtain ⟨E,e⟩ := pre
  have ex : K++(List.replicate t a).flatten <+: (List.replicate (t+t) b).flatten :=
    ⟨E,by rw [eq,List.append_assoc,e,flatten_replicate_add]⟩
  obtain ⟨Z,z⟩ := S41.pow_prefix_pow a (by unfold t; omega : n ≤ t)
  exact ⟨t+t,by unfold t;omega,List.IsPrefix.trans ⟨Z,by rw [List.append_assoc,z]⟩ ex⟩

private theorem ten_can (h : Ready T D L U R a S) : ∃ Z, L++ten a++Z ∈ T.Can k := by
  obtain ⟨H,e⟩ : ten a <+: U := S44b.prefix_pow_comparable
    (List.prefix_refl (List.replicate 10 a).flatten) ⟨S,h.eq⟩
    (by rw [ten,length_flatten_replicate];have := h.large;omega)
  have can := h.can
  rw [← e] at can
  exact ⟨H++R,by simpa only [List.append_assoc] using can⟩

private theorem no_offset (sel : D.Rel = Selection.nextRel T k)
    (h : Ready T D L U R a S) (g : Ready T D L' V R' b S')
    (move : K++ten a = ten b++K) (cls : T.can k L = T.can k (L'++K)) :
    K = [] ∧ L = L' ∧ a = b := by
  obtain ⟨q,lq,pre⟩ := extend_slide g.root.prim.length_pos move (n+10)
  have extended : K++U <+: (List.replicate q b).flatten := by
    refine List.IsPrefix.trans ⟨S++ten a,?_⟩ pre
    rw [flatten_replicate_add,← h.eq]
    simp only [ten,List.append_assoc]
  have anchor : K++ten a <+: (List.replicate q b).flatten := by
    refine List.IsPrefix.trans ⟨(List.replicate n a).flatten,?_⟩ pre
    rw [Nat.add_comm n 10,flatten_replicate_add,List.append_assoc]
    rfl
  obtain ⟨Z,can⟩ := ten_can h
  obtain ⟨Y,can'⟩ := ten_can g
  have longer := T.ih11 k le_rfl b L' Y L' Y g.root.prim g.root.red g.root.fresh can' can' q lq
  obtain ⟨E,e⟩ := anchor
  have second : L'++K++ten a++(E++Y) ∈ T.Can k := by
    rw [← e] at longer
    simpa only [List.append_assoc] using longer
  have m : Marker T k (ten a) := ⟨a,h.root.prim,h.root.red,h.root.fresh,rfl⟩
  have eq := fixed_prefix T le_rfl m can second cls
  have nil := (h.maximal.2 K [] L' R eq (List.nil_append _).symm
    ⟨b,(at_root sel h.pos).mpr g.root,q,by rw [List.append_nil];exact extended.isInfix⟩).1
  rw [nil,List.append_nil] at eq
  rw [nil,List.nil_append,List.append_nil] at move
  have sz := congrArg List.length move
  simp only [ten,length_flatten_replicate] at sz
  unfold ten at move
  change a++(List.replicate 9 a).flatten = b++(List.replicate 9 b).flatten at move
  exact ⟨nil,eq,(List.append_inj move (by omega)).1⟩

local notation "cv" => T.toTower.cls k

private theorem recover_prefix (anchor : T.can k P = T.can k (L++ten (invRev a))) :
    cv L = cv P * cv (ten a) := by
  have e := (T.toTower.cls_eq_iff le_rfl).mpr anchor
  rw [show ten (invRev a) = invRev (ten a) from (S41.invRev_pow ..).symm,
    T.toTower.cls_append,T.toTower.cls_invRev] at e
  rw [e,inv_mul_cancel_right]

private theorem anchor_pair (sel : D.Rel = Selection.nextRel T k)
    (h : Ready T D L U R a S) (g : Ready T D L' V R' b S')
    (bar : Bar F W p I)
    (ht : W = P++ten (invRev a)++Q) (gt : W = P'++ten (invRev b)++Q')
    (hc : T.can k P = T.can k (L++ten (invRev a)))
    (gc : T.can k P' = T.can k (L'++ten (invRev b)))
    (pa : p = a.length) (pb : p = b.length) (lo : I.start ≤ P.length)
    (hi : P'.length+10*p ≤ I.stop) (le : P.length ≤ P'.length) : L = L' ∧ a = b := by
  obtain ⟨H,rfl,slide⟩ := overlap_anchors bar ht gt (by rw [ten_size,pa])
    (by rw [ten_size,pb]) lo hi le
  have move : invRev H++ten a = ten b++invRev H := by
    simpa only [ten,FreeGroup.invRev_append,S41.invRev_pow,FreeGroup.invRev_invRev] using
      congrArg invRev slide.symm
  refine (no_offset sel h g move ?_).2
  apply (T.toTower.cls_eq_iff le_rfl).mp
  have cl := congrArg (T.toTower.cls k) move
  rw [T.toTower.cls_append,T.toTower.cls_append] at cl
  rw [T.toTower.cls_append,recover_prefix hc,recover_prefix gc,T.toTower.cls_append,
    mul_assoc _ (cv (ten b)),← cl,T.toTower.cls_invRev]
  group

/-- A fixed target interval uniquely determines the source of a turn,
including both endpoints of its original interval. -/
theorem returnUnique (sel : D.Rel = Selection.nextRel T k) : ReturnUnique T D := by
  intro W V V' p I J J' e f
  have hn : 1 ≤ n := by obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := e;exact h.pos
  obtain ⟨left,target⟩ := e.bars sel hn
  have right := (f.bars sel hn).1
  obtain ⟨L,U,R,a,S,X,G,Y,h,g,pa,rfl,out,l,x,u,y⟩ := e
  obtain ⟨L',U',R',b,S',X',G',Y',h',g',pb,rfl,out',l',x',u',y'⟩ := f
  obtain ⟨P,Q,hp,lo,hi,hc⟩ := h.anchor sel g
  obtain ⟨P',Q',hp',lo',hi',hc'⟩ := h'.anchor sel g'
  have same : L = L' ∧ a = b := by
    rcases le_total P.length P'.length with le|le
    · exact anchor_pair sel h h' target (out.trans hp) (out'.trans hp') hc hc'
        pa pb (by omega) (by unfold Span.stop;omega) le
    · obtain ⟨r,t⟩ := anchor_pair sel h' h target (out'.trans hp') (out.trans hp) hc' hc
        pb pa (by omega) (by unfold Span.stop;omega) le
      exact ⟨r.symm,t.symm⟩
  obtain ⟨rfl,rfl⟩ := same
  have eq := congrArg (T.toTower.cls k) (out.symm.trans out')
  rw [← g.result,← g'.result,Diamond.leftClass T L U R S,Diamond.leftClass T L U' R' S',
    h.eq,h'.eq] at eq
  have w := (T.toTower.cls_eq_iff le_rfl).mp (mul_left_cancel eq)
  rw [T.ih6 k le_rfl _ h.can,T.ih6 k le_rfl _ h'.can] at w
  rw [w] at left
  exact ⟨w,(left.inject right (l.trans l'.symm)).1⟩

end Transport

open Descending (State)
variable {N M : ℕ} {O Y : Config m} {hn : 1 ≤ n}

/-- Simultaneous transport along all shared sites. Either chart may
traverse any of its chosen edges backwards. -/
theorem Cube.relate {p q : ℕ → ℕ} (g : Cube T D hn N p O) (f : Cube T D hn M q Y)
    {x y a b : State} (word : (g.v x).w = (f.v y).w)
    (bits : MatchBits N M (g.v x) (f.v y) a b) :
    (g.v (renameBits x a)).w = (f.v (renameBits y b)).w ∧
    ∀ i j, MatchSites N M (g.v x) (f.v y) i j →
      MatchSites N M (g.v (renameBits x a)) (f.v (renameBits y b)) i j :=
  g.relate_of f word bits (fun _ _ _ _ _ => Transport.returnUnique g.rules.selected)

end Burnside253.Paths.Track
end

-- Burnside253/PhasePrice
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Incoming
open Adaptive Descending

structure Variation (p q : ℕ) (f g : ℤ) (a b : Bool) : Prop where
  flat : f = g → a = b
  high : a = true → 65*p ≤ g ∧ (q ≤ p → 74*p ≤ g)
  low : b = false → f < 106*p ∧ (q ≤ p → f < 97*p)

variable {p q : ℕ} {f f' g g' : ℤ} {a b a' b' : Bool}

theorem Variation.adjust {flag : Bool} (v : Variation p q f g a b)
    (raw : f < g + 21*p) (near : q ≤ p → f < g + 12*p) :
    price p f f' a a' flag < price p g g' b b' flag + 21*p ∧
    (q ≤ p → price p f f' a a' flag < price p g g' b b' flag + 12*p) := by
  have up : price p f f' a a' flag ≤ f ∨ (a = true ∧ price p f f' a a' flag < 86*p) := by
    rcases price_band (on:=flag) (p:=p) (f:=f) (g:=f') (a:=a) (b:=a') with e|e
    · exact .inl e.le
    cases a
    · exact .inl (e.2.2.2.2.2.2.1 rfl).le
    · exact .inr ⟨rfl,e.2.2.2.1⟩
  have dn : g ≤ price p g g' b b' flag ∨ (b = false ∧ 85*p < price p g g' b b' flag) := by
    rcases price_band (on:=flag) (p:=p) (f:=g) (g:=g') (a:=b) (b:=b') with e|e
    · exact .inl e.ge
    cases b
    · exact .inr ⟨rfl,e.2.2.1⟩
    · exact .inl (e.2.2.2.2.2.2.2 rfl)
  have := v.low
  have := v.high
  rcases up with small|⟨ha,lt⟩ <;> rcases dn with big|⟨hb,gt⟩
  · exact ⟨by omega,fun le => by have := near le;omega⟩
  · obtain ⟨u,w⟩ := v.low hb
    exact ⟨by omega,fun le => by have := w le;omega⟩
  · obtain ⟨u,w⟩ := v.high ha
    exact ⟨by omega,fun le => by have := w le;omega⟩
  · exact ⟨by omega,fun _ => by omega⟩

end Burnside253.Incoming

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry site orientedTag live State)
open Incoming (Variation price proposed eligible)
variable {m n k N i j p q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {I J : Span} {X Y : Config m} {r : ℕ → ℕ}
    {O : Config m} {A : Chain} {g : Cube T D hn N r O}

private theorem transfer_price (sel : D.Rel = Selection.nextRel T k)
    (step : Step T D hn N r j X Y) (old : Ordered (nextRoots T hn) N r X)
    (now : Ordered (nextRoots T hn) N r Y) (hi : On N i) (hj : On N j)
    (near : i+1 = j ∨ j+1 = i) :
    let P := fun (Z : Config m) a => Marked (nextRoots T hn) Z.w (r i) (Z.s i) a
    ((X.s i).width = (Y.s i).width → (P X 85 ↔ P Y 85)) ∧
      (∀ a, 50 ≤ a → (P X (a+20) → P Y a) ∧ (P Y (a+20) → P X a)) ∧
      (r j ≤ r i → ∀ a, 50 ≤ a → (P X (a+11) → P Y a) ∧ (P Y (a+11) → P X a)) := by
  have bar := old.bar _ hi
  have bar' := now.bar _ hi
  rcases near with right|left
  · have keep := step.left _ hi (by omega)
    have lt := old.lt _ _ hi hj (by omega)
    have lt' := now.lt _ _ hi hj (by omega)
    have bound : cost i j (r i) ≤ 21*r i := by unfold cost; split <;> omega
    exact ⟨Marked.equal_front bar bar' keep,
      fun _ big => Marked.slide_front step.side sel bar bar' lt lt' keep (by omega) bound,
      fun sm _ big => Marked.slide_near_front sm step.side sel bar bar' lt lt' keep (by omega) bound⟩
  · have keep := step.right _ hi (by omega)
    have lt := old.lt _ _ hj hi (by omega)
    have lt' := now.lt _ _ hj hi (by omega)
    have bound : cost j i (r i) ≤ 21*r i := by unfold cost; split <;> omega
    exact ⟨fun eq => Marked.equal_back bar bar' keep eq sel,
      fun _ big => Marked.slide_back step.side sel bar bar' lt lt' keep (by omega) bound,
      fun sm _ big => Marked.slide_near_back sm step.side sel bar bar' lt lt' keep (by omega) bound⟩

theorem column_var {a b : Bool} {q : ℕ} {X Y : Config m}
    (old : Ordered (nextRoots T hn) N r X)
    (now : Ordered (nextRoots T hn) N r Y) (hi : On N i)
    (ta : a = true ↔ Marked (nextRoots T hn) X.w (r i) (X.s i) 85)
    (tb : b = true ↔ Marked (nextRoots T hn) Y.w (r i) (Y.s i) 85)
    (move : X = Y ∨ ∃ j, On N j ∧ q = r j ∧ (i+1 = j ∨ j+1 = i) ∧
      (Step T D hn N r j X Y ∨ Step T D hn N r j Y X))
    (sel : D.Rel = Selection.nextRel T k) :
    Variation (r i) q (X.s i).width (Y.s i).width a b := by
  let P := fun (Z : Config m) a => Marked (nextRoots T hn) Z.w (r i) (Z.s i) a
  have x := old.bar _ hi
  have y := now.bar _ hi
  have pay : ((X.s i).width = (Y.s i).width → (P X 85 ↔ P Y 85)) ∧
      (∀ j, 50 ≤ j → P X (j+20) → P Y j) ∧
      (q ≤ r i → ∀ j, 50 ≤ j → P X (j+11) → P Y j) := by
    rcases move with rfl|⟨j,hj,rfl,near,step|step⟩
    · exact ⟨fun _ => .rfl,fun _ _ h => Marked.weaken h,fun _ _ _ h => Marked.weaken h⟩
    · obtain ⟨eq,u,v⟩ := transfer_price sel step old now hi hj near
      exact ⟨eq,fun _ l => (u _ l).1,fun s _ l => (v s _ l).1⟩
    · obtain ⟨eq,u,v⟩ := transfer_price sel step now old hi hj near
      exact ⟨fun e => (eq e.symm).symm,fun _ l => (u _ l).2,fun s _ l => (v s _ l).2⟩
  constructor
  · intro e
    exact Bool.eq_iff_iff.mpr (ta.trans ((pay.1 (by exact_mod_cast e)).trans tb.symm))
  · intro e
    exact ⟨by exact_mod_cast (pay.2.1 65 (by decide) (ta.mp e)).width,
      fun s => by exact_mod_cast (pay.2.2 s 74 (by decide) (ta.mp e)).width⟩
  · intro e
    have no : ¬ P Y 85 := by intro m;have := tb.mpr m;rw [e] at this;cases this
    constructor
    · by_contra! big
      apply no
      exact pay.2.1 85 (by decide) (Marked.of_long x (by exact_mod_cast big))
    · intro s
      by_contra! big
      apply no
      exact pay.2.2 s 85 (by decide) (Marked.of_long x (by exact_mod_cast big))

open Cube (patch)
theorem Records.variation (h : Records g A) (hi : live A i) (d l s a b : Bool) :
    let t := site A i d; let tag := orientedTag A i d
    Variation t.p t.q (t.F l s a) (t.F l s b) (tag l s a) (tag l s b) := by
  have on := h.isOn.mp hi
  have pos := on.1
  cases d
  · change Variation (entry A i).p (entry A (i-1)).p ((entry A i).F a s l)
      ((entry A i).F b s l) ((entry A i).tag a s l) ((entry A i).tag b s l)
    rw [h.reading _ hi,h.reading _ hi,h.period _ hi]
    apply column_var (g.valid (patch i a s l)).toOrdered (g.valid (patch i b s l)).toOrdered
      on (h.tags _ hi _ _ _) (h.tags _ hi _ _ _) _ g.rules.selected
    by_cases hj : On N (i-1)
    · have e := g.pair hj (patch i false s l)
      rw [Cube.updL on,Cube.updL on] at e
      cases a <;> cases b
      · exact .inl rfl
      · exact .inr ⟨_,hj,h.period _ (h.isOn.mpr hj),.inr (by omega),.inl e⟩
      · exact .inr ⟨_,hj,h.period _ (h.isOn.mpr hj),.inr (by omega),.inr e⟩
      · exact .inl rfl
    exact .inl (by cases a <;> cases b <;> simp [g.flatL hj])
  · change Variation (entry A i).p (entry A (i+1)).p ((entry A i).F l s a)
      ((entry A i).F l s b) ((entry A i).tag l s a) ((entry A i).tag l s b)
    rw [h.reading _ hi,h.reading _ hi,h.period _ hi]
    apply column_var (g.valid (patch i l s a)).toOrdered (g.valid (patch i l s b)).toOrdered
      on (h.tags _ hi _ _ _) (h.tags _ hi _ _ _) _ g.rules.selected
    by_cases hj : On N (i+1)
    · have e := g.pair hj (patch i l s false)
      rw [Cube.updR,Cube.updR] at e
      cases a <;> cases b
      · exact .inl rfl
      · exact .inr ⟨_,hj,h.period _ (h.isOn.mpr hj),.inl rfl,.inl e⟩
      · exact .inr ⟨_,hj,h.period _ (h.isOn.mpr hj),.inl rfl,.inr e⟩
      · exact .inl rfl
    exact .inl (by cases a <;> cases b <;> simp [g.flatR hj])

theorem Records.eligible (h : Records g A) (good : Incoming.Valid A n) (hi : live A i) :
    Incoming.eligible A i := by
  intro d l s a b
  have t := good.table _ hi d
  have v := h.variation hi d l s a b
  have pair := v.adjust (flag:=(entry A i).bonus) (f':=(site A i d).F l (!s) a) (g':=(site A i d).F l (!s) b)
    (a':=orientedTag A i d l (!s) a) (b':=orientedTag A i d l (!s) b)
    (t.col l s a b) (fun small => t.small small l s a b)
  refine ⟨pair.1,pair.2,?_⟩
  intro e e'
  simp only [proposed,e,e',v.flat e,(h.variation hi d l (!s) a b).flat e']


theorem Cube.updC (i : ℕ) (l b r u : Bool) :
    Function.update (patch i l b r) i u = patch i l u r := by
  funext j
  by_cases h : j = i <;> simp [patch,h]

open Incoming (paySite pay_as band)

theorem compare_price {p f g : ℤ}
    (small : f < 86*p) (pair : 171*p+2 ≤ f+g) :
    price p f g false true true < price p g f true false true := by
  simp only [price,band, Bool.false_eq_true,↓reduceIte, true_and,not_false_eq_true,
    Bool.true_eq_false,ne_eq, and_true]
  split_ifs <;> omega

theorem Records.paid_low (h : Records g A) (good : Incoming.Valid A n) (hi : live A i)
    (lb : 191 ≤ n) {l s b : Bool} (miss : (entry A i).tag l s b = false) :
    (paySite A i true).F l s b < (paySite A i true).F l (!s) b := by
  have on := h.isOn.mp hi
  have step := g.pair on (patch i l false b)
  rw [Cube.updC,Cube.updC] at step
  have high : (entry A i).tag l (!s) b = true := by
    have tags : (entry A i).tag l false b = true ∨ (entry A i).tag l true b = true := by
      rw [h.tags _ hi,h.tags _ hi]
      exact complementary_marks (hn:=hn) step.side g.rules.selected (by omega)
    cases s <;> simp_all only [Bool.not_false,Bool.not_true,Bool.false_eq_true,false_or,or_false]
  have lo : (entry A i).F l s b < 86*(entry A i).p := by
    rw [h.reading _ hi,h.period _ hi]
    suffices g.w (patch i l s b) i < 86*r i by exact_mod_cast this
    by_contra! big
    have := (h.tags _ hi l s b).mpr (Marked.of_long ((g.valid _).bar _ on) big)
    rw [miss] at this
    cases this
  have sum : 171*(entry A i).p+2 ≤ (entry A i).F l s b+(entry A i).F l (!s) b := by
    rw [h.reading _ hi,h.reading _ hi,h.period _ hi]
    have t := (step.side.cost g.rules.selected).1
    have u := Nat.mul_le_mul_right (r i) lb
    norm_cast
    unfold Cube.w
    cases s <;> simp only [Bool.not_true,Bool.not_false] <;> omega
  rw [pay_as (h.eligible good hi),pay_as (h.eligible good hi)]
  simp only [proposed,site,orientedTag,↓reduceIte,Bool.not_not,miss,high]
  rw [h.boost i hi]
  by_cases eq : n = 191
  · rw [decide_eq_true eq]
    exact compare_price lo sum
  have t := ((good.table i hi true).sum l s b).1
  have big := mul_le_mul_of_nonneg_right (show (192:ℤ) ≤ n by omega) (Int.natCast_nonneg (entry A i).p)
  simp only [site,↓reduceIte,Adaptive.Site.H] at t
  simp only [price,decide_eq_false eq,Bool.false_eq_true,false_and,↓reduceIte]
  omega

end Burnside253.Paths.Track
end

-- Burnside253/PhaseSpread
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m N i j : ℕ} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)} {X : Config m}

theorem Ordered.marked_sum (o : Ordered F N p X) (hi : On N i)
    (h : Marked F X.w (p i) (X.s i) j) :
    j*p i + touch N X (i-1) + touch N X i < (X.s i).width + 20*p i := by
  have bar := o.bar _ hi
  obtain ⟨x,cx,px,rx,a,lo,up,clean⟩ := h
  have pos := bar.pos
  have left : (X.s i).start + touch N X (i-1) < a + 10*p i := by
    by_cases hl : On N (i-1)
    swap
    · simp only [touch,hl,false_and,ite_false];omega
    rw [touch_left hi hl]
    have old := o.bar _ hl
    have lt := o.lt _ _ hl hi (by have := hi.1;omega)
    have ends := old.order bar lt
    obtain ⟨_,z,cz,_,rz⟩ := old
    by_cases inter : (X.s i).start ≤ (X.s (i-1)).stop
    · have mt : Match x z (X.s i).start ((X.s (i-1)).contact (X.s i)) :=
        rx.common rz.toReads le_rfl lt.le ends.le le_rfl
      rw [←px]
      exact mt.clean_left cx cz (Ne.symm (rz.distinct rx lt ends inter)) lo clean
    unfold Span.contact;omega
  have right : a+j*p i+touch N X i < (X.s i).stop + 10*p i := by
    by_cases hr : On N (i+1)
    swap
    · simp only [touch,hr,and_false,ite_false];omega
    rw [touch_right hi hr]
    have next := o.bar _ hr
    have lt := o.lt _ _ hi hr (by omega)
    have ends := bar.order next lt
    obtain ⟨_,z,cz,_,rz⟩ := next
    by_cases inter : (X.s (i+1)).start ≤ (X.s i).stop
    · have mt : Match x z (X.s (i+1)).start ((X.s i).contact (X.s (i+1))) :=
        rx.common rz.toReads lt.le le_rfl le_rfl ends.le
      have ck : x.clean (a+j*p i) := by rw [←px];exact (x.clean_mul _ _).mpr clean
      have u := mt.clean_right cx cz (rx.distinct rz lt ends inter)
        (by rw [Span.contact,Nat.add_sub_of_le inter];exact up) ck
      rw [px] at u
      unfold Span.contact;omega
    unfold Span.contact;omega
  unfold Span.stop at right
  omega

end Burnside253.Paths.Track
end

-- Burnside253/GapReserve
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! # A 31-period reading in a gap protects the two boundary marks

Remove the opposite boundary turn last. The intervening reading in
the output shields the mark being measured. Thus the width does not
change and the bound with one unspent neighbouring turn still applies. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open Descending (State)

variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m}
    {x : State} {M : Span}

namespace Cube
variable (g : Cube T D hn N p O)

/-- Turning the right boundary off preserves the left mark exactly. -/
theorem gap_front_mark (bar : Bar (nextRoots T hn) (g.v x).w r M)
    (gap : Gap N (g.v x) j M) (big : Marked (nextRoots T hn) (g.v x).w r M 30) (hj : On N j) :
    (g.v (Function.update x (j+1) false)).s j = (g.v x).s j := by
  by_cases h : j+1 ∈ active N x
  · obtain ⟨on,yes⟩ := mem_active.mp h
    have e := g.pair on x
    rw [← yes,Function.update_eq_self] at e
    have old := (g.valid (Function.update x (j+1) false)).bar _ hj
    have copy := (GapShield.protected_marked g.rules.selected e.side bar
      ((g.valid x).bar _ hj) (gap.left _ hj le_rfl) (gap.right _ on (by omega)) big).1
    exact (old.inject copy (e.left _ hj (by omega)).same).1
  · have eq : g.v (Function.update x (j+1) false) = g.v x := by
      apply g.agree
      intro i hi
      by_cases a : i = j+1
      · subst i
        rw [Function.update_self]
        cases b : x (j+1)
        · rfl
        exact (h (mem_active.mpr ⟨hi,b⟩)).elim
      rw [Function.update_of_ne a]
    rw [eq]

/-- Coordinates from the right endpoint are equally stable. -/
theorem gap_back_mark (bar : Bar (nextRoots T hn) (g.v x).w r M)
    (gap : Gap N (g.v x) j M) (big : Marked (nextRoots T hn) (g.v x).w r M 30) (hj : On N (j+1)) :
    ((g.v (Function.update x j false)).s (j+1)).reflect
      (g.v (Function.update x j false)).w.length =
    ((g.v x).s (j+1)).reflect (g.v x).w.length := by
  by_cases h : j ∈ active N x
  · obtain ⟨on,yes⟩ := mem_active.mp h
    have e := g.pair on x
    rw [← yes,Function.update_eq_self] at e
    have old := ((g.valid (Function.update x j false)).bar _ hj).mirror g.rules.selected
    have now := (g.valid x).bar _ hj
    have turned := (g.valid x).bar _ on
    have first := (GapShield.reflect_lt bar now).mpr (gap.right _ hj (by omega))
    have last := (GapShield.reflect_lt turned bar).mpr (gap.left _ on le_rfl)
    have copy := (GapShield.protected_marked g.rules.selected (e.side.mirror g.rules.selected)
      (bar.mirror g.rules.selected) (now.mirror g.rules.selected) first last (big.mirror (by decide) (bar.mirror g.rules.selected))).1
    exact (old.inject copy (Front.same (e.right _ hj (by omega)))).1
  · have eq : g.v (Function.update x j false) = g.v x := by
      apply g.agree
      intro i hi
      by_cases a : i = j
      · subst i
        rw [Function.update_self]
        cases b : x j
        · rfl
        exact (h (mem_active.mpr ⟨hi,b⟩)).elim
      rw [Function.update_of_ne a]
    rw [eq]

theorem gap_front (bar : Bar (nextRoots T hn) (g.v x).w r M)
    (gap : Gap N (g.v x) j M) (big : 31*r ≤ M.width) (hj : On N j) :
    (g.v (Function.update x (j+1) false)).s j = (g.v x).s j := by
  exact g.gap_front_mark bar gap (Marked.of_long bar big) hj

theorem gap_back (bar : Bar (nextRoots T hn) (g.v x).w r M)
    (gap : Gap N (g.v x) j M) (big : 31*r ≤ M.width) (hj : On N (j+1)) :
    ((g.v (Function.update x j false)).s (j+1)).reflect
      (g.v (Function.update x j false)).w.length =
    ((g.v x).s (j+1)).reflect (g.v x).w.length := by
  exact g.gap_back_mark bar gap (Marked.of_long bar big) hj

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/ExtraShield
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! If a mark from the original list lies strictly between two readings,
the first intervening mark is protected on the left and the last one
is protected on the right. In the case of a single intervening mark
the two protections combine by additivity. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State)
open Square (Bar Span)
variable {m n k i j r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {O : Config m} {p : ℕ → ℕ} {hn : 1 ≤ n} {x : State}
    {I J : Span} {F : Roots (Fin m × Bool)}

namespace Cube
variable (g : Cube T D hn N p O)

private theorem no_left (bar : Bar (nextRoots T hn) (g.v x).w r I)
    (long : Marked (nextRoots T hn) (g.v x).w r I 30)
    (off : ∀ t, On N t → ((g.v x).s t).start = I.start → x t = false)
    (hi : On N i) (lt : I.start < ((g.v x).s i).start)
    (first : ∀ t, On N t → t < i → ((g.v x).s t).start ≤ I.start) :
    g.w (Function.update x (i-1) false) i = g.w x i := by
  by_cases prev : On N (i-1)
  swap
  · unfold w
    rw [show g.v (Function.update x (i-1) false) = g.v x by
      apply g.agree
      intro t ht
      exact Function.update_of_ne (by rintro rfl; contradiction) ..]
  have hi' := hi.1
  rcases (first _ prev (by omega)).eq_or_lt with eq|low
  · rw [←off _ prev eq,Function.update_eq_self]
  have gap : Gap N (g.v x) (i-1) I := by
    refine ⟨prev.2,?_,?_⟩
    · intro t ht le
      rcases le.eq_or_lt with rfl|a
      · exact low
      exact ((g.valid _).lt _ _ ht prev a).trans low
    · intro t ht gt
      rcases (show i ≤ t by omega).eq_or_lt with rfl|a
      · exact lt
      exact lt.trans ((g.valid _).lt _ _ hi ht a)
  have e := congrArg Span.width (g.gap_back_mark bar gap long (by rw [Nat.sub_add_cancel hi'];exact hi))
  simp only [Span.width_reflect,Nat.sub_add_cancel hi'] at e
  exact e

private theorem no_right (bar : Bar (nextRoots T hn) (g.v x).w r I)
    (long : Marked (nextRoots T hn) (g.v x).w r I 30)
    (off : ∀ t, On N t → ((g.v x).s t).start = I.start → x t = false)
    (hi : On N i) (lt : ((g.v x).s i).start < I.start)
    (last : ∀ t, On N t → i < t → I.start ≤ ((g.v x).s t).start) :
    g.w (Function.update x (i+1) false) i = g.w x i := by
  by_cases succ : On N (i+1)
  swap
  · unfold w
    rw [show g.v (Function.update x (i+1) false) = g.v x by
      apply g.agree
      intro t ht
      exact Function.update_of_ne (by rintro rfl; contradiction) ..]
  rcases (last _ succ (by omega)).eq_or_lt with eq|low
  · rw [←off _ succ eq.symm,Function.update_eq_self]
  have gap : Gap N (g.v x) i I := by
    refine ⟨hi.2,?_,?_⟩
    · intro t ht le
      rcases le.eq_or_lt with rfl|a
      · exact lt
      exact ((g.valid _).lt _ _ ht hi a).trans lt
    · intro t ht gt
      rcases (show i+1 ≤ t by omega).eq_or_lt with rfl|a
      · exact low
      exact low.trans ((g.valid _).lt _ _ succ ht a)
  exact congrArg Span.width (g.gap_front_mark bar gap long hi)

private theorem mark_restore (hi : On N i) (x : State) (j : ℕ) (ne : i ≠ j)
    (eq : g.w (Function.update x j false) i = g.w x i)
    (mark : g.mark (Function.update x j false) i 45) : g.mark x i 45 := by
  by_cases hj : On N j
  swap
  · have e : g.v (Function.update x j false) = g.v x := by
      apply g.agree
      intro u hu
      exact Function.update_of_ne (by rintro rfl;contradiction) ..
    unfold Cube.mark at *
    rwa [e] at mark
  cases bit : x j
  · rwa [←bit,Function.update_eq_self] at mark
  have step := g.pair hj x
  rw [←bit,Function.update_eq_self] at step
  have old := (g.valid (Function.update x j false)).bar _ hi
  have now := (g.valid x).bar _ hi
  rcases lt_or_gt_of_ne ne with lt|gt
  · have h := step.left _ hi lt
    exact Marked.copy_front mark now h.same (Marked.take_prefix h.full h.same)
      (by have := old.1;omega) eq.le
  · have h := step.right _ hi gt
    have rev := Marked.mirror mark (by decide) (old.mirror g.rules.selected)
    exact Marked.unmirror now (by decide)
      (rev.copy_front (now.mirror g.rules.selected) (Front.same h)
        (Marked.take_prefix (Front.full h) (Front.same h))
        (by rw [Span.width_reflect];have := old.1;omega) eq.le)

theorem mark_clear (hi : On N i) (initial : g.mark zero i 45) (x : State)
    (l : x (i-1) = false) (r : x (i+1) = false) : g.mark x i 45 := by
  by_cases act : x i = true
  · apply Marked.of_long ((g.valid x).bar _ hi)
    have low := (g.valid x).turned i hi (by simp [hi,act])
    simp [debt,l,r] at low
    omega
  by_cases h : ∃ j ∈ active N x, j+1 < i ∨ i+1 < j
  · obtain ⟨j,mj,away⟩ := h
    obtain ⟨hj,hx⟩ := mem_active.mp mj
    have eq := g.far hi hj away x
    rw [← hx,Function.update_eq_self] at eq
    apply g.mark_restore hi x j (by omega) eq
    exact mark_clear hi initial (Function.update x j false)
      (by rw [Function.update_of_ne (show i-1 ≠ j by omega)];exact l)
      (by rw [Function.update_of_ne (show i+1 ≠ j by omega)];exact r)
  have same : g.v x = g.v zero := by
    apply g.agree
    intro j hj
    by_contra! bad
    have yes : x j = true := by simpa [zero] using bad
    have diff : j ≠ i := by rintro rfl; contradiction
    have diff' : j ≠ i-1 := by intro e;rw [e,l] at yes;contradiction
    have diff'' : j ≠ i+1 := by intro e;rw [e,r] at yes;contradiction
    exact h ⟨j,mem_active.mpr ⟨hj,yes⟩,by omega⟩
  unfold mark at *
  rwa [same]
termination_by (active N x).card
decreasing_by
  rw [active_minus]; exact Finset.card_erase_lt_of_mem mj

theorem no_losses (hi : On N i) (initial : g.mark zero i 45)
    (left : g.w (Function.update x (i-1) false) i = g.w x i)
    (right : g.w (Function.update x (i+1) false) i = g.w x i) :
    g.mark x i 45 := by
  let a := Function.update (Function.update x (i-1) false) (i+1) false
  have pos := hi.1
  have top : g.w a i = g.w x i := by
    have add := g.additive hi (x i)
    rw [g.reduce hi,g.reduce hi x] at left right
    rw [g.reduce hi a,g.reduce hi x]
    simp only [a,Function.update_self,Function.update_of_ne (show i-1 ≠ i+1 by omega),
      Function.update_of_ne (show i+1 ≠ i-1 by omega),Function.update_of_ne (show i ≠ i+1 by omega),
      Function.update_of_ne (show i ≠ i-1 by omega)] at left right ⊢
    cases el : x (i-1) <;> cases er : x (i+1) <;> rw [el,er] at left right <;> omega
  apply g.mark_restore hi x (i-1) (by omega) left
  apply g.mark_restore hi _ (i+1) (by omega) (top.trans left.symm)
  exact g.mark_clear hi initial a (by simp [a,show i-1 ≠ i+1 by omega]) (by simp [a])

theorem wide_hidden
    (initial : ∀ i, On N i → g.mark zero i 45)
    (left : Bar (nextRoots T hn) (g.v x).w r I) (right : Bar (nextRoots T hn) (g.v x).w w J)
    (long : Marked (nextRoots T hn) (g.v x).w r I 30) (long' : Marked (nextRoots T hn) (g.v x).w w J 30)
    (off : ∀ t, On N t → ((g.v x).s t).start = I.start → x t = false)
    (off' : ∀ t, On N t → ((g.v x).s t).start = J.start → x t = false)
    (hidden : ∃ i, On N i ∧ I.start < ((g.v x).s i).start ∧ ((g.v x).s i).start < J.start) :
    WideGap (nextRoots T hn) (g.v x).w I J := by
  let P := fun i => On N i ∧ I.start < ((g.v x).s i).start ∧ ((g.v x).s i).start < J.start
  let a := Nat.find hidden
  let b := Nat.findGreatest P N
  obtain ⟨ha,la,ra⟩ : P a := Nat.find_spec hidden
  obtain ⟨hb,lb,rb⟩ : P b := Nat.findGreatest_spec ha.2 (P:=P) ⟨ha,la,ra⟩
  have l := g.no_left left long off ha la (by
    intro t ht lt
    by_contra! bad
    exact lt.not_ge (Nat.find_min' hidden ⟨ht,bad,((g.valid x).lt _ _ ht ha lt).trans ra⟩))
  have r := g.no_right right long' off' hb rb (by
    intro t ht gt
    by_contra! bad
    exact gt.not_ge (Nat.le_findGreatest ht.2 (P:=P) ⟨ht,lb.trans ((g.valid x).lt _ _ hb ht gt),bad⟩))
  refine ⟨_,_,(g.valid x).bar _ ha,la,ra,?_⟩
  rcases (show a ≤ b from Nat.le_findGreatest ha.2 (P:=P) ⟨ha,la,ra⟩).eq_or_lt with eq|lt
  · rw [eq] at l ha ⊢
    exact .inl (g.no_losses ha (initial _ ha) l r).width
  right
  refine ⟨?_,_,_,(g.valid x).bar _ hb,(g.valid x).lt _ _ ha hb lt,rb,?_⟩
  · exact (g.restore29 ha x (a-1) (by have := ha.1;omega) l
      ((g.valid _).beside_mark (i:=a-1) ha (by simp) (.inr (Nat.sub_add_cancel ha.1)))).width
  · exact (g.restore29 hb x (b+1) (by omega) r
      ((g.valid _).beside_mark (i:=b+1) hb (by simp) (.inl rfl))).width
end Cube
end Burnside253.Paths.Track
end

-- Burnside253/ReflectCube
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! # Reflection of a whole cube of marked words

The complete input list fixes the reverse numbering and all periods.
After each turn the unaffected endpoints identify every other image,
including those too short to enter a new complete index. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open Descending (State)
open FreeGroup (invRev)
open Square (Bar Span)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {A B C E O Y : Config m} {p q : ℕ → ℕ}

structure Reflected (N : ℕ) (p q : ℕ → ℕ) (A B : Config m) : Prop where
  word : B.w = invRev A.w
  span : ∀ i, On N i → B.s (N+1-i) = (A.s i).reflect A.w.length
  period : ∀ i, On N i → q (N+1-i) = p i

theorem On.reverse (hi : On N i) : On N (N+1-i) := by
  unfold On at *;omega

namespace Reflected

theorem width (h : Reflected N p q A B) (hi : On N i) :
    (B.s (N+1-i)).width = (A.s i).width := by rw [h.span _ hi];rfl

theorem start (h : Reflected N p q A B) (hi : On N i) :
    (B.s (N+1-i)).start = A.w.length - (A.s i).stop := by rw [h.span _ hi];rfl

theorem stop (h : Reflected N p q A B) (hi : On N i)
    (fit : (A.s i).stop ≤ A.w.length) :
    (B.s (N+1-i)).stop = A.w.length - (A.s i).start := by
  rw [h.span _ hi,Span.end_refl fit]

theorem symm {F : Roots (Fin m × Bool)} (h : Reflected N p q A B)
    (ord : Ordered F N p A) : Reflected N q p B A := by
  refine ⟨by rw [h.word,FreeGroup.invRev_invRev],?_,?_⟩
  · intro j hj
    have e := h.span _ hj.reverse
    rw [show N+1-(N+1-j)=j by have := hj.2;omega] at e
    rw [e,h.word,FreeGroup.invRev_length,Span.refl_twice (ord.bar _ hj.reverse).bound]
  · intro j hj
    have e := h.period _ hj.reverse
    rw [show N+1-(N+1-j)=j by have := hj.2;omega] at e
    exact e.symm

theorem step (h : Reflected N p q A B) (sel : D.Rel = Selection.nextRel T k)
    (oi : Ordered (nextRoots T hn) N p A) (oc : Ordered (nextRoots T hn) N p C)
    (oe : Ordered (nextRoots T hn) N q E) (hi : On N i)
    (u : Step T D hn N p i A C) (v : Step T D hn N q (N+1-i) B E) :
    Reflected N p q C E := by
  have side := v.side
  rw [h.word,h.span _ hi,h.period _ hi] at side
  have rev := u.side.mirror sel
  have cls := multiplier rev side rfl rfl
  rw [mul_assoc,inv_mul_cancel,mul_one] at cls
  have w := Bridge.can_eq side.can rev.can cls
  refine ⟨w,?_,h.period⟩
  intro j hj
  have e := oe.bar _ hj.reverse
  rw [w] at e
  have c := (oc.bar _ hj).mirror sel
  have il := hi.2
  have jl := hj.2
  rcases lt_trichotomy j i with lt|rfl|gt
  · have b : B.w.length-(B.s (N+1-j)).stop = E.w.length-(E.s (N+1-j)).stop :=
      Front.same (v.right _ hj.reverse (by omega))
    have same := (u.left _ hj lt).same
    have ba := (oi.bar j hj).bound
    have bc := (oc.bar j hj).bound
    rw [h.word,h.stop hj ba,w,FreeGroup.invRev_length,FreeGroup.invRev_length] at b
    apply e.ends c
    rw [Span.end_refl bc,FreeGroup.invRev_length]
    unfold Span.stop at ba bc
    omega
  · exact (e.inject c (side.fixed_start rev sel rfl rfl)).1
  · have b := (v.left _ hj.reverse (by omega)).same
    rw [h.start hj] at b
    exact (e.inject c (b.symm.trans (Front.same (u.right _ hj gt)))).1

end Reflected

namespace Cube
variable (g : Cube T D hn N p O)

theorem reflect_from (f : Cube T D hn N q Y)
    (base : Reflected N p q O Y) {x y : State}
    (bits : ∀ i, On N i → y (N+1-i) = x i) :
    Reflected N p q (g.v x) (f.v y) := by
  by_cases h : ∃ i, i ∈ active N x
  · obtain ⟨i,mem⟩ := h
    obtain ⟨hi,xi⟩ := mem_active.mp mem
    have yi := (bits i hi).trans xi
    have eq : ∀ j, On N j →
        Function.update y (N+1-i) false (N+1-j) = Function.update x i false j := by
      intro j hj
      by_cases e : j = i
      · subst j; simp
      have ne : N+1-j ≠ N+1-i := by have := hi.2;have := hj.2;omega
      rw [Function.update_of_ne ne,Function.update_of_ne e,bits _ hj]
    have small := reflect_from f base eq
    have u := g.pair hi x
    have v := f.pair hi.reverse y
    rw [← xi,Function.update_eq_self] at u
    rw [← yi,Function.update_eq_self] at v
    exact small.step g.rules.selected (g.valid _).toOrdered (g.valid _).toOrdered
      (f.valid _).toOrdered hi u v
  · have a : ∀ i, On N i → x i = false := by
      intro i hi
      cases e : x i
      · rfl
      exact (h ⟨i,mem_active.mpr ⟨hi,e⟩⟩).elim
    have b : ∀ j, On N j → y j = false := by
      intro j hj
      have z := (bits _ hj.reverse).trans (a _ hj.reverse)
      rw [show N+1-(N+1-j) = j by have := hj.2;omega] at z
      exact z
    rw [g.agree (y:=zero) a,f.agree (y:=zero) b,g.start,f.start]
    exact base
termination_by (active N x).card
decreasing_by
  rw [active_minus]
  exact Finset.card_erase_lt_of_mem mem

theorem reflect_patch (f : Cube T D hn N q Y)
    (base : Reflected N p q O Y) (hi : On N i) (l b r : Bool) :
    Reflected N p q (g.v (patch i l b r)) (f.v (patch (N+1-i) r b l)) := by
  apply g.reflect_from f base
  intro j hj
  have pos := hi.1
  have ii := hi.2
  have jj := hj.2
  have e : N+1-j = N+1-i ↔ j = i := by omega
  have e₁ : N+1-j = N+1-i-1 ↔ j = i+1 := by omega
  have e₂ : N+1-j = N+1-i+1 ↔ j = i-1 := by omega
  simp only [patch,e,e₁,e₂]
  split_ifs <;> first | rfl | omega

theorem reflect_width (f : Cube T D hn N q Y)
    (base : Reflected N p q O Y) (hi : On N i) (l b r : Bool) :
    g.w (patch i l b r) i = f.w (patch (N+1-i) r b l) (N+1-i) :=
  ((g.reflect_patch f base hi l b r).width hi).symm

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/Mirror49
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Reversing one particular admissible choice of marks. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar span)
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
variable {m n k N i u : ℕ} {F : Roots (Fin m × Bool)}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {X : Wd m} {I : Span} {p q : ℕ → ℕ} {O Y : Config m}

def LightL (F : Roots (Fin m × Bool)) (X : Wd m) (u : ℕ) (I : Span) : Prop :=
  Marked F X u I 50 ∨ ∀ v J, Bar F X v J → Square.Rich F X v J →
    J.start < I.start → J.contact I < 2*u

def LightR (F : Roots (Fin m × Bool)) (X : Wd m) (u : ℕ) (I : Span) : Prop :=
  Marked F X u I 50 ∨ ∀ v J, Bar F X v J → Square.Rich F X v J →
    I.start < J.start → I.contact J < 2*u

theorem Anchors.left_iff {w : Square.Label m} :
    Anchors.Left F X w ↔ LightL F X w.line.p (span w) := by
  apply or_congr Iff.rfl
  constructor
  · intro low v J _ rich45
    obtain ⟨z,hz,rfl,rfl⟩ := rich45.hit
    exact fun lt => lt_of_not_ge (fun ge => low ⟨z,hz,lt,ge⟩)
  · rintro low ⟨v,hv,lt,ge⟩
    exact ge.not_gt (low _ _ (Square.marked_bar hv) (ordered_rich hv) lt)

theorem Anchors.right_iff {w : Square.Label m} :
    Anchors.Right F X w ↔ LightR F X w.line.p (span w) := by
  apply or_congr Iff.rfl
  constructor
  · intro low v J _ rich45
    obtain ⟨z,hz,rfl,rfl⟩ := rich45.hit
    exact fun lt => lt_of_not_ge (fun ge => low ⟨z,hz,lt,ge⟩)
  · rintro low ⟨v,hv,lt,ge⟩
    exact ge.not_gt (low _ _ (Square.marked_bar hv) (ordered_rich hv) lt)

theorem Anchors.lights {w : Square.Label m} :
    Anchors.Admissible F X w ↔ LightL F X w.line.p (span w) ∨ LightR F X w.line.p (span w) := by
  rw [← Anchors.left_iff,← Anchors.right_iff]
  unfold Anchors.Admissible Anchors.Left Anchors.Right
  tauto

theorem Anchors.both {w : Square.Label m} :
    Anchors.Required F X w ↔ Essential F X w.line.p (span w) := by
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨l,r⟩ v J _ rich45
    obtain ⟨z,hz,rfl,rfl⟩ := rich45.hit
    exact ⟨fun lt => lt_of_not_ge (fun ge => l ⟨z,hz,lt,ge⟩),
      fun lt => lt_of_not_ge (fun ge => r ⟨z,hz,lt,ge⟩)⟩
  · intro low
    constructor
    · rintro ⟨v,hv,lt,ge⟩
      exact ge.not_gt ((low _ _ (Square.marked_bar hv) (ordered_rich hv)).1 lt)
    · rintro ⟨v,hv,lt,ge⟩
      exact ge.not_gt ((low _ _ (Square.marked_bar hv) (ordered_rich hv)).2 lt)

theorem LightL.mirror (h : LightL (nextRoots T hn) X u I)
    (bar : Bar (nextRoots T hn) X u I) :
    LightR (nextRoots T hn) (invRev X) u (I.reflect X.length) := by
  rcases h with full|low
  · exact .inl (full.mirror (by decide) (bar.mirror (D:=withRoots T) rfl))
  right
  intro v J b rich45 lt
  have back := b.mirror (D:=withRoots T) rfl
  have hit := rich_mirror rich45
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at back hit
  have rev : (J.reflect X.length).reflect X.length = J := by
    have := b.bound
    rw [FreeGroup.invRev_length] at this
    exact Span.refl_twice this
  rw [← rev] at lt ⊢
  rw [Span.reflect_contact back.bound bar.bound]
  exact low _ _ back hit ((Marked.reflect_lt back bar).mp lt)

theorem LightR.mirror (h : LightR (nextRoots T hn) X u I)
    (bar : Bar (nextRoots T hn) X u I) :
    LightL (nextRoots T hn) (invRev X) u (I.reflect X.length) := by
  rcases h with full|low
  · exact .inl (full.mirror (by decide) (bar.mirror (D:=withRoots T) rfl))
  right
  intro v J b rich45 lt
  have back := b.mirror (D:=withRoots T) rfl
  have hit := rich_mirror rich45
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at back hit
  have rev : (J.reflect X.length).reflect X.length = J := by
    have := b.bound
    rw [FreeGroup.invRev_length] at this
    exact Span.refl_twice this
  rw [← rev] at lt ⊢
  rw [Span.reflect_contact bar.bound back.bound]
  exact low _ _ back hit ((Marked.reflect_lt bar back).mp lt)

theorem Index.lights (ix : Index F N p O) (hi : On N i) :
    LightL F O.w (p i) (O.s i) ∨ LightR F O.w (p i) (O.s i) := by
  obtain ⟨a,_,s,d,good⟩ := ix.picked _ hi
  rw [s,d]
  exact Anchors.lights.mp good

theorem Index.mirrored (ix : Index (nextRoots T hn) N p O) :
    ∃ q Y, Reflected N p q O Y ∧ Index (nextRoots T hn) N q Y ∧
      Ordered (nextRoots T hn) N q Y := by
  classical
  let Y : Config m := ⟨invRev O.w,fun j => if On N j then
      (O.s (N+1-j)).reflect O.w.length else ⟨0,0⟩⟩
  let q := fun j => p (N+1-j)
  have yj (j : ℕ) (hj : On N j) : Y.s j = (O.s (N+1-j)).reflect O.w.length := by
    simp only [Y,hj,ite_true]
  have rev : Reflected N p q O Y := by
    refine ⟨rfl,?_,?_⟩
    · intro i hi
      rw [yj _ hi.reverse,show N+1-(N+1-i)=i by have := hi.2;omega]
    · intro i hi
      unfold q
      rw [show N+1-(N+1-i)=i by have := hi.2;omega]
  have ord : Ordered (nextRoots T hn) N q Y := by
    constructor
    · intro j hj
      rw [yj _ hj]
      exact (ix.bar hj.reverse).mirror (D:=withRoots T) rfl
    · intro i j hi hj lt
      rw [yj _ hi,yj _ hj]
      exact (Marked.reflect_lt (ix.bar hj.reverse) (ix.bar hi.reverse)).mpr
        (ix.lt _ _ hj.reverse hi.reverse (by have := hj.2;omega))
    · intro i hi
      simp only [Y,hi,ite_false]
  refine ⟨q,Y,rev,⟨?_,?_,ord.lt⟩,ord⟩
  · intro j hj
    have hit := rich_mirror (ix.rich45 hj.reverse)
    have chosen : LightL (nextRoots T hn) Y.w (q j) (Y.s j) ∨
        LightR (nextRoots T hn) Y.w (q j) (Y.s j) := by
      rw [yj _ hj]
      rcases ix.lights hj.reverse with l|r
      · exact .inr (l.mirror (ix.bar hj.reverse))
      exact .inl (r.mirror (ix.bar hj.reverse))
    obtain ⟨u,hu,per,sp⟩ := hit.hit
    have a : Y.s j = span u := (yj j hj).trans sp
    have b : q j = u.line.p := per.symm
    refine ⟨_,hu,a,b,Anchors.lights.mpr ?_⟩
    rwa [a,b] at chosen
  · intro w hw req
    have old := (Anchors.both.mp req).mirror (Square.marked_bar hw)
    have reg := rich_mirror (ordered_rich hw)
    change Essential _ (invRev (invRev O.w)) _ ((span w).reflect (invRev O.w).length) at old
    change Square.Rich _ (invRev (invRev O.w)) _ ((span w).reflect (invRev O.w).length) at reg
    rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at old reg
    obtain ⟨i,hi,s,d⟩ := ix.essential reg old
    refine ⟨_,hi.reverse,?_,(rev.period _ hi).trans d⟩
    rw [rev.span _ hi,s,Span.refl_twice]
    have b := (Square.marked_bar hw).bound
    rwa [rev.word,FreeGroup.invRev_length] at b

#print axioms Index.mirrored
end Burnside253.Paths.Track
end

-- Burnside253/PriorityDepth
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! For the left cut position, two consecutive prefix classes suffice.
No comparison with the mark to the right is used. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {F : Roots (Fin m × Bool)} {I J : Span} {p q : ℕ}
    {U V A B P Q P' Q' M H K : Wd m}
local notation "cv" => T.toTower.cls k

namespace Bridge
theorem depth_le (a : Bar F (P++M++U) p I) (b : Bar F (P'++M++V) p J)
    (l : P.length < I.start) (r : P'.length < J.start)
    {s : ℕ} (room : s+p ≤ M.length)
    (u : I.start ≤ P.length+s) (_v : J.start ≤ P'.length+s)
    (u' : P.length+s+p ≤ I.stop) (v' : P'.length+s+p ≤ J.stop) :
    I.start-P.length ≤ J.start-P'.length := by
  by_contra! bad
  have pos := a.pos
  obtain ⟨_,x,_,xp,h⟩ := a
  obtain ⟨_,y,_,yp,g⟩ := b
  let t := I.start-P.length-1
  have e : P.length+t+1=I.start := by unfold t;omega
  have le : J.start ≤ P'.length+t := by unfold t;omega
  apply h.left _ e
  calc
    _ = M[t]? := at_middle _ _ _ (by omega)
    _ = (P'++M++V)[P'.length+t]? := (at_middle _ _ _ (by omega)).symm
    _ = some (y.letter (P'.length+t)) := g.at_pos _ le (by omega)
    _ = some (y.letter (P'.length+(t+p))) := by rw [← Nat.add_assoc,← yp,y.periodic]
    _ = (P'++M++V)[P'.length+(t+p)]? := (g.at_pos _ (by omega) (by omega)).symm
    _ = M[t+p]? := at_middle _ _ _ (by omega)
    _ = (P++M++U)[P.length+(t+p)]? := (at_middle _ _ _ (by omega)).symm
    _ = some (x.letter (P.length+(t+p))) := h.at_pos _ (by omega) (by omega)
    _ = _ := by rw [← Nat.add_assoc,← xp,x.periodic]

theorem depth (a : Pair.Gate (T.Can k) A) (b : Pair.Gate (T.Can k) B)
    (u : U ∈ T.Can k) (v : V ∈ T.Can k)
    (pu : Pair.Cut U A P) (qu : Pair.Cut U B Q)
    (pv : Pair.Cut V A P') (qv : Pair.Cut V B Q')
    {z : FreeGroup (Fin m) ⧸ T.toTower.N k} (pl : cv P' = z*cv P) (ql : cv Q' = z*cv Q)
    (hu : Bar F U p I) (hv : Bar F V p J)
    (lu : P.length < I.start) (lv : P'.length < J.start)
    (cu : I.start ≤ Q.length) (cv' : J.start ≤ Q'.length)
    (du : Q.length+p ≤ I.stop) (dv : Q'.length+p ≤ J.stop)
    (len : p ≤ B.length) : Q.length-I.start = Q'.length-J.start := by
  obtain ⟨H,eq,eq'⟩ := a.interval b u v pu qu pv qv (by omega) pl ql
  obtain ⟨X,xx⟩ := qu
  obtain ⟨Y,yy⟩ := qv
  subst Q Q'
  simp only [List.length_append] at cu cv' du dv ⊢
  rw [xx,List.append_assoc P H] at hu
  rw [yy,List.append_assoc P' H] at hv
  have room := Nat.add_le_add_left len H.length
  rw [← List.length_append] at room
  have l := depth_le hu hv lu lv room cu cv' du dv
  have r := depth_le hv hu lv lu room cv' cu dv du
  omega
end Bridge
end Burnside253.Paths.Track
end

-- Burnside253/PriorityPosition
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! The unturned retained cut has coordinate 21p. The other retained
cut has coordinate -31p. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Descending (State SetB)
variable {m n k N N' i j i' j' : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D D' : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ} {x y : State}
    {O O' : Config m}
local notation "cv" => T.toTower.cls k
local notation "G" => FreeGroup (Fin m) ⧸ T.toTower.N k

namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D' hn N' p' O')

noncomputable def depth (x : State) (i : ℕ) :=
  if hi : On N i then (g.retained11 x hi).choose.length - ((g.v x).s i).start else 0

noncomputable def coord (x : State) (i : ℕ) : ℤ :=
  if x i then (g.depth x i : ℤ) - 31*(p i:ℤ) else 21*(p i:ℤ) - (g.depth x i:ℤ)

theorem two_depth (l : On N i) (r : On N j) (l' : On N' i') (r' : On N' j')
    (lt : i < j) (lt' : i' < j')
    (h : O.phase p j = O'.phase p' j') (bit : x j = y j')
    {z : G} (e : cv (O'.pre j') = z*cv (O.pre j))
    (prev : Linked T (g.v x) (f.v y) i i' (p i) (f.corr y j'*z*(g.corr x j)⁻¹))
    (pp : p i = p' i') : g.depth x j = f.depth y j' := by
  unfold depth
  rw [dite_eq_left r,dite_eq_left r']
  have va := g.valid x
  have vb := f.valid y
  have prior := vb.bar _ l'
  rw [← pp] at prior
  obtain ⟨A,P,P',a,ln,pu,pv,pl,sp,ep,sp',ep'⟩ := prev
  obtain ⟨qu,cu,du,eu⟩ := (g.retained11 x r).choose_spec
  obtain ⟨qv,cv',dv,ev⟩ := (f.retained11 y r').choose_spec
  generalize (f.retained11 y r').choose = Q' at qv cv' dv ev ⊢
  generalize (g.retained11 x r).choose = Q at qu cu du eu ⊢
  have per := g.phase_length r
  have pe : p' j' = p j := by rw [← f.phase_length r',← h,per]
  have b := vb.bar j' r'
  rw [pe] at b dv
  rw [← h,← bit] at qv ev
  refine (Bridge.one_align va.can vb.can a (g.signed_root r (x j)) pu pv qu qv pl ?_
    (va.bar _ l) prior (va.bar _ r) b (va.lt _ _ l r lt) (vb.lt _ _ l' r' lt')
    sp (by omega) sp' (by omega) cu (by omega) cv' (by omega) (by omega) ?_).2
  · rw [eu,ev,e]
    group
  · rw [signedRoot]
    split <;> simp only [FreeGroup.invRev_length,per]

theorem consecutive (l : On N i) (r : On N (i+1)) (l' : On N' i') (r' : On N' (i'+1))
    (hl : O.phase p i = O'.phase p' i') (hr : O.phase p (i+1) = O'.phase p' (i'+1))
    (bl : x i = y i') (br : x (i+1) = y (i'+1))
    {z : G} (el : cv (O'.pre i') = z*cv (O.pre i))
    (er : cv (O'.pre (i'+1)) = z*cv (O.pre (i+1))) :
    g.coord x (i+1) = f.coord y (i'+1) := by
  have prev := g.link f l l' hl bl el
  rw [← g.link_step f l l' hl bl el] at prev
  have dl := g.two_depth f l r l' r' (by omega) (by omega) hr br er prev
    (by rw [← g.phase_length l,← f.phase_length l',hl])
  have eq : p (i+1) = p' (i'+1) := by rw [← g.phase_length r,← f.phase_length r',hr]
  rw [coord,coord,dl,eq,br]
end Cube
end Burnside253.Paths.Track
end

-- Burnside253/PriorityRule
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Centre from the two left endpoints. An empty allowed set is handled
by a dummy zero. It is never used at an active position of a valid chain. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open FreeGroup (invRev)
open Descending (State SetB)
variable {m n k N i j u q K r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {p : ℕ → ℕ}
    {O : Config m} {L a U : Wd m}

namespace Cube
variable (g : Cube T D hn N p O)

def selectEnd (s : Bool) (L : SetB) (c : Bool → ℤ) :=
  if L false then
    if L true then (if s then min (c false) (c true) else max (c false) (c true))
    else c false
  else if L true then c true else 0

noncomputable def leftAt (j : ℕ) (b l : Bool) :=
  g.coord (patch j l b false) j

noncomputable def center (j : ℕ) (L : SetB) :=
  selectEnd false L (g.leftAt j false) + selectEnd true L (g.leftAt j true)

noncomputable def priority (code : Wd m → ℕ) : Priorities :=
  fun j L _ => Priority.winner code (O.phase p j) ((n:ℤ)*p j) (g.center j L)

/-- The choice of the right neighbour has no effect on the left
coordinate, even if other distant positions are changed simultaneously. -/
theorem coord_left {x y : State} (l : On N i) (r : On N (i+1))
    (bl : x i = y i) (br : x (i+1) = y (i+1)) :
    g.coord x (i+1) = g.coord y (i+1) :=
  g.consecutive g l r l r rfl rfl bl br (z:=1) (by rw [one_mul]) (by rw [one_mul])

theorem actual_left (hj : On N j) (pos : 1 < j) (x : State) :
    g.coord x j = g.leftAt j (x j) (x (j-1)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.1.ne'
  apply g.coord_left (i:=i) ⟨by omega,by have := hj.2;omega⟩ hj
  · simp [patch]
  · simp [patch]

end Cube

namespace LongList
variable (h : LongList N O p i r L a q K u) (g : Cube T D hn N p O)
include h

theorem data (e : O.w = L++(List.replicate q a).flatten++U)
    (lo : i ≤ j) (hi : j ≤ i+u*r) :
    O.phase p j = O.phase p (j+r) ∧
    T.toTower.cls k (O.pre (j+r)) = T.toTower.cls k (L++a++invRev L) * T.toTower.cls k (O.pre j) := by
  obtain ⟨_,l,r,b⟩ := h.block j lo hi
  exact O.vertex_period T e l r (h.periods _ lo hi) b

theorem left_coords (e : O.w = L++(List.replicate q a).flatten++U)
    (lo : i < j) (hi : j ≤ i+u*r) (b : Bool) :
    g.leftAt j b = g.leftAt (j+r) b := by
  have pos := h.first
  have top : (u+1)*r=u*r+r := Nat.succ_mul u r
  obtain ⟨ha,ea⟩ := h.data (T:=T) (j:=j-1) e (by omega) (by omega)
  obtain ⟨hb,eb⟩ := h.data (T:=T) e lo.le hi
  funext l
  let x := Cube.patch j l b false
  let y := Cube.patch (j+r) l b false
  have bl : x (j-1) = y (j-1+r) := by
    simp [x,y,Cube.patch,show j-1 ≠ j by omega,
      show j-1+r=j+r-1 by omega,show j+r-1 ≠ j+r by omega]
  have br : x j = y (j+r) := by simp [x,y,Cube.patch]
  have key := g.consecutive g (x:=x) (y:=y) (h.valid (j:=j-1) (by omega) (by omega))
    (h.valid (by omega) (by omega)) (h.valid (j:=j-1+r) (by omega) (by omega))
    (h.valid (by omega) (by omega)) ha
  rw [show j-1+1=j by omega,show j-1+r+1=j+r by omega] at key
  exact key hb bl br ea eb

theorem tie (e : O.w = L++(List.replicate q a).flatten++U)
    (lo : i < j) (hi : j ≤ i+u*r) (code : Wd m → ℕ) :
    g.priority code j = g.priority code (j+r) := by
  funext s t
  unfold Cube.priority Cube.center
  rw [(h.data (T:=T) e lo.le hi).1,h.periods _ lo.le hi,
    h.left_coords g e lo hi false,h.left_coords g e lo hi true]

end LongList
end Burnside253.Paths.Track
end

-- Burnside253/TransportPriority
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! The affine change of endpoints needed to rebase the tie rule. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State Chain SetB swap entry live)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {O Y : Config m} {p p' : ℕ → ℕ} {hn : 1 ≤ n} {x : State}

namespace Cube

def axis (b : Bool) (o z : ℤ) : ℤ := if b then o-z else z-o

theorem selectEnd_axis {L : SetB} (ok : ∃ l, L l = true)
    (s b t : Bool) (o : ℤ) (c : Bool → ℤ) :
    selectEnd s L (fun l => axis b o (c (swap t l))) =
    axis b o (selectEnd (swap b s) (fun l => L (swap t l)) c) := by
  cases l : L false <;> cases r : L true
  · obtain ⟨v,h⟩ := ok
    cases v <;> simp_all
  all_goals
    cases t <;> cases b <;> cases s <;>
      simp [selectEnd,axis,swap,l,r] <;> omega

variable (g : Cube T D hn N p O) (f : Cube T D hn N p' Y)

/-- A single signed affine transformation, independent of both bits. -/
def changeAt (i : ℕ) (b t : Bool) (o : ℤ) : Prop :=
  ∀ s l, f.leftAt i s l = axis b o (g.leftAt i (swap b s) (swap t l))

theorem center_axis {b t : Bool} {o : ℤ} {L : SetB}
    (h : g.changeAt f i b t o) (ok : ∃ l, L l = true) :
    f.center i L = axis b (2*o) (g.center i (fun l => L (swap t l))) := by
  have e (s : Bool) : f.leftAt i s = fun l => axis b o (g.leftAt i (swap b s) (swap t l)) :=
    funext (h s)
  unfold center
  rw [e false,e true,selectEnd_axis ok,selectEnd_axis ok]
  cases b <;> simp only [axis,swap,Bool.false_eq_true,↓reduceIte,Bool.not_false,
    Bool.not_true] <;> omega

variable {code : Wd m → ℕ}

theorem priority_axis (base : g.v x = Y) (hi : On N i)
    (inj : Function.Injective code) (odd : n%2 = 1)
    (size : x i = true → 2 ≤ p i)
    {t : Bool} {o : ℤ}
    (phase : Y.phase p' i = signedRoot (Priority.phase (O.phase p i) o) (x i))
    (ch : g.changeAt f i (x i) t o)
    {L R S : SetB} (ok : ∃ l, L l = true) :
    f.priority code i L R = swap (x i) (g.priority code i (fun l => L (swap t l)) S) := by
  have per := g.rebase_period f base hi
  have rt := g.phase_root hi
  unfold priority
  rw [phase,← per,g.center_axis f ch ok]
  cases b : x i
  · exact Priority.winner_shift code _ _ _ _
  · exact Priority.winner_flip code inj rt.prim rt.red
      (by rw [g.phase_length hi]; exact size b) odd
      (by rw [g.phase_length hi]) _ _

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/TransportPriorityPhase
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The signed phase after rebasing is forced by the retained cut. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open Descending (State Chain SetB swap entry live)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {O Y : Config m} {p p' : ℕ → ℕ} {hn : 1 ≤ n} {x : State}
namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D hn N p' Y)

include f

theorem rebase_rotate (base : g.v x = Y) (hi : On N i) :
    (Y.phase p' i).rotate (g.depth x i) = signedRoot (O.phase p i) (x i) := by
  have per := g.rebase_period f base hi
  have len := f.phase_length hi
  let a := signedRoot (O.phase p i) (x i)
  have al : a.length = p' i := by
    unfold a signedRoot
    split <;> simp only [FreeGroup.invRev_length,g.phase_length hi,per]
  obtain ⟨⟨U,cut⟩,lo,up,_⟩ := (g.retained11 x hi).choose_spec
  unfold depth
  rw [dite_eq_left hi]
  generalize (g.retained11 x hi).choose = Q at cut lo up ⊢
  rw [base] at cut lo up ⊢
  obtain ⟨_,y,_,py,run⟩ := (f.valid zero).bar _ hi
  rw [f.start] at run
  have pos := y.pos
  rw [per] at up
  have e : Y.w = Q ++ a ++ U := cut
  change _ = a
  apply List.ext_getElem (by rw [List.length_rotate,len,al])
  intro j h₁ h₂
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem h₁,← List.getElem?_eq_getElem h₂,
    List.getElem?_rotate (by omega),len]
  let d := Q.length-(Y.s i).start
  have lt := Nat.mod_lt (j+d) (show 0 < p' i by omega)
  unfold d at lt
  have e' := at_middle Q a U h₂
  rw [← e] at e'
  rw [Config.phase,List.getElem?_take,ite_eq_left lt,List.getElem?_drop,
    ← e',run.at_pos _ (by omega) (by omega),run.at_pos _ (by omega) (by omega)]
  have z := periodic_add_mul y.periodic ((Y.s i).start+(j+d)%p' i) ((j+d)/p' i)
  rw [py, Nat.add_assoc,Nat.mod_add_div',show (Y.s i).start+(j+d)=Q.length+j by
    unfold d;omega] at z
  exact congrArg some z.symm

theorem rebase_phase (base : g.v x = Y) (hi : On N i) :
    Y.phase p' i = signedRoot (Priority.phase (O.phase p i) (g.coord x i)) (x i) := by
  have e := g.rebase_rotate f base hi
  rw [← Priority.phase_nat] at e
  have h := congrArg (fun a => Priority.phase a (-(g.depth x i : ℤ))) e
  simp only [Priority.phase_add,add_neg_cancel] at h
  rw [show Priority.phase (Y.phase p' i) 0 = Y.phase p' i by simp [Priority.phase]] at h
  rw [h,coord]
  cases bit : x i <;> simp only [signedRoot,Bool.false_eq_true,↓reduceIte]
  · apply Priority.phase_mod
    rw [g.phase_length hi,sub_eq_neg_add,Int.add_mul_emod_self_right]
  rw [Priority.phase_neg,neg_neg]
  apply congrArg FreeGroup.invRev
  apply Priority.phase_mod
  rw [g.phase_length hi,Int.sub_mul_emod_self_right]

end Cube
namespace Records
variable {g : Cube T D hn N p O} {f : Cube T D hn N p' Y} {R S : Chain}
    {code : Wd m → ℕ}

theorem solve_priority (h : Records g R) (h' : Records f S) (base : g.v x = Y)
    (good : Incoming.Valid R n) (inj : Function.Injective code) (odd : n%2 = 1)
    (hs : Selection.UpTo T k) (hk : 0 < k)
    (tg : ∀ i, live R i → (entry R i).tie = g.priority code i)
    (tf : ∀ i, live S i → (entry S i).tie = f.priority code i)
    (change : ∀ i, live S i → ∀ L R : SetB,
      (∀ z, Descending.optimal (Descending.site S i true) L R z) →
      g.changeAt f i (x i) (Descending.Mirror.mask S x i false) (g.coord x i)) :
    f.v (Incoming.solve S n) = g.v (Incoming.solve R n) := by
  apply h.solve_rebase h' base good
  intro i hi L R both
  have on := h'.isOn.mp hi
  have ch := change i hi L R both
  have size := (g.phase_root on).length_ge_two hs hk
  rw [g.phase_length on] at size
  obtain ⟨l,_,hl,_,_⟩ := both false
  simp only [id_eq,Bool.false_eq_true,↓reduceIte,tf i hi,tg i (h.isOn.mpr on)]
  exact g.priority_axis f base on inj odd (fun _ => size) (g.rebase_phase f base on) ch ⟨l,hl⟩

end Records
end Burnside253.Paths.Track
end

-- Burnside253/TransportChange
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Exact variation of a cut under changes to the left. -/
namespace Burnside253.Paths.Track.Cube
open BurnsideOdd BurnsideOdd.Ind Geometry Windows LocalGeometry
open Descending (State Chain SetB swap entry live)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {O Y : Config m} {p p' : ℕ → ℕ} {hn : 1 ≤ n} {x y : State}
    (g : Cube T D hn N p O) (f : Cube T D hn N p' Y)
local notation "cv" => T.toTower.cls k

theorem depth_eq (hi : On N i) {P : Wd m} (pre : P <+: (g.v x).w)
    (cls : cv P = g.corr x i * cv (O.pre i) * cv (offset (O.phase p i) (x i))) :
    g.depth x i = P.length - ((g.v x).s i).start := by
  rw [depth,dite_eq_left hi]
  have spec := (g.retained11 x hi).choose_spec
  have other := spec.1.prefix
  congr 1
  apply canonical_simple T le_rfl (g.valid x).can _ _ other.length_le pre.length_le
  rw [← List.prefix_iff_eq_take.mp other,← List.prefix_iff_eq_take.mp pre]
  exact (T.toTower.cls_eq_iff le_rfl).mp (spec.2.2.2.trans cls.symm)

theorem depth_left (hi : On N i) (same : fromIndex x i = fromIndex y i) :
    g.w x i + g.depth y i = g.w y i + g.depth x i := by
  let z := fromIndex x i
  obtain ⟨P,h,l,r,u⟩ := g.seed (x:=z) hi (fun _ => active_after)
  have move (t : State) (eq : z = fromIndex t i) :
      g.depth t i + (((g.v z).s i).stop - P.length) = g.w t i := by
    have back := g.back_left (x:=z) (y:=t) hi
      (by rw [eq];intro j _ e;unfold fromIndex at e;split at e <;> simp_all)
      (by rw [eq];intro j _ hj;simp [fromIndex,hj])
    obtain ⟨Q,cut,ql,qr,keep,v⟩ := Back.shift T back ((g.valid _).bar i hi).bound
      ((g.valid t).bar i hi).bound h (by split <;> omega) r
    have e : z i = t i := by rw [eq];simp [fromIndex]
    have val : cv Q = g.corr t i * cv (O.pre i) * cv (offset (O.phase p i) (t i)) := by
      rw [v,u,e,corr,← eq,← mul_assoc]
    rw [g.depth_eq hi cut.prefix val,w]
    unfold Square.Span.stop at keep qr r ⊢
    omega
  have a := move x rfl
  have b := move y same
  omega

theorem leftAt_diff (hi : On N i) (b l u : Bool) :
    g.leftAt i b l - g.leftAt i b u =
      if b then (g.w (patch i l b false) i : ℤ) - g.w (patch i u b false) i
      else (g.w (patch i u b false) i : ℤ) - g.w (patch i l b false) i := by
  have a := g.depth_left (x:=patch i l b false) (y:=patch i u b false) hi (by
    funext j
    by_cases h : i ≤ j
    · have ne : j ≠ i-1 := by have := hi.1;omega
      simp [fromIndex,h,patch,ne]
    simp [fromIndex,h])
  simp only [leftAt,coord,show patch i l b false i = b by simp [patch],
    show patch i u b false i = b by simp [patch]]
  split <;> omega

theorem rebase_width (base : g.v x = Y) (hi : On N i) (b l : Bool) :
    f.w (patch i l b false) i =
      g.w (patch i (swap (x (i-1)) l) (swap (x i) b) (x (i+1))) i := by
  have := hi.1
  unfold w
  rw [g.rebase f base]
  have eq := g.reduce hi (renameBits x (patch i l b false))
  have lft : patch i l b false (i-1) = l := by simp [patch,show i-1 ≠ i by omega]
  have mid : patch i l b false i = b := by simp [patch]
  have rgt : patch i l b false (i+1) = false := by simp [patch,show i+1 ≠ i-1 by omega]
  unfold renameBits at eq
  rw [lft,mid,rgt,show swap (x (i+1)) false = x (i+1) by cases x (i+1) <;> rfl] at eq
  exact eq

theorem rebase_diff (base : g.v x = Y) (hi : On N i) (b : Bool) :
    f.leftAt i b true - f.leftAt i b false =
      axis (x i) 0 (g.leftAt i (swap (x i) b) (swap (x (i-1)) true) -
        g.leftAt i (swap (x i) b) (swap (x (i-1)) false)) := by
  have a := g.additive hi false
  have c := g.additive hi true
  rw [f.leftAt_diff hi,g.leftAt_diff hi,g.rebase_width f base hi,g.rebase_width f base hi]
  cases x i <;> cases x (i-1) <;> cases x (i+1) <;> cases b <;>
    simp only [axis,swap,Bool.false_eq_true,↓reduceIte,Bool.not_true,Bool.not_false] at * <;> omega

theorem change_of_two {S : Chain} (hf : Records f S)
    (base : g.v x = Y) (hi : live S i)
    (anchor : ∀ b, f.leftAt i b false =
      axis (x i) (g.coord x i) (g.leftAt i (swap (x i) b) (swap (x (i-1)) false))) :
    g.changeAt f i (x i) (Descending.Mirror.mask S x i false) (g.coord x i) := by
  intro b l
  have on := hf.isOn.mp hi
  have both (t : Bool) : f.leftAt i b t =
      axis (x i) (g.coord x i) (g.leftAt i (swap (x i) b) (swap (x (i-1)) t)) := by
    cases t
    · exact anchor b
    have h := g.rebase_diff f base on b
    have a := anchor b
    unfold axis at a h ⊢
    by_cases bit : x i = true <;> simp only [bit,Bool.false_eq_true,↓reduceIte] at a h ⊢ <;> omega
  unfold Descending.Mirror.mask
  split
  · next s =>
    have flat := s.elim (hf.ends hi false) (fun e => e.1)
    have e : (entry S i).F false b false = (entry S i).F true b false := flat false b
    rw [hf.reading i hi,hf.reading i hi] at e
    have eq : f.leftAt i b false = f.leftAt i b true := by
      have d := f.leftAt_diff on b false true
      split at d <;> omega
    have h := both (swap (x (i-1)) l)
    rw [Descending.swap_swap] at h
    rw [Descending.swap_none,← h]
    cases l <;> cases x (i-1) <;> simp [eq,swap]
  · exact both l

end Burnside253.Paths.Track.Cube
end

-- Burnside253/ReflectChoice
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! Reversing a tied table exchanges the two rows of allowed neighbours.
The column minima determine both extremes of the left endpoint. This
gives the exact transformation of the centre used by the priority rule. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (Chain State live entry swap SetB site optimal)
open Cube (patch)
variable {m n k N i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {A B : Chain}
    {code : Wd m → ℕ} {L R : SetB}

/-- Local data at corresponding labels of a word and its inverse. -/
structure ReflectedAt (g : Cube T D hn N p O) (f : Cube T D hn N q Y)
    (i j : ℕ) : Prop where
  period : q j = p i
  phase : Y.phase q j = Priority.flipAt (O.phase p i) (g.w zero i)
  widths : ∀ l b r, g.w (patch i l b r) i = f.w (patch j r b l) j
  tags : ∀ l b r, g.mark (patch i l b r) i 85 ↔ f.mark (patch j r b l) j 85
  coord : ∀ l b r, f.leftAt j b r = (g.w zero i : ℤ) - (if b then (n:ℤ)*p i else 0)
    - g.leftAt i b l
    - (if b then -(g.w (patch i l b r) i : ℤ) else (g.w (patch i l b r) i : ℤ))

variable {g : Cube T D hn N p O} {f : Cube T D hn N q Y}

theorem Cube.selectEnd_extreme {b l : Bool} {c : Bool → ℤ} (hl : L l = true)
    (best : ∀ t, L t = true → if b then c l ≤ c t else c t ≤ c l) :
    selectEnd b L c = c l := by
  have h₁ := best false
  have h₂ := best true
  cases l <;> cases b <;> cases u : L false <;> cases v : L true <;>
    simp [selectEnd,u,v] at hl h₁ h₂ ⊢ <;> omega

namespace ReflectedAt
variable (h : ReflectedAt g f i j)
include h

/-- A minimum of a row forces both selected endpoints simultaneously. -/
theorem extremes (rec : Records g A) (hi : On N i) {l b r : Bool}
    (hl : L l = true) (hr : R r = true)
    (best : ∀ x, L x = true → ∀ y, R y = true →
      (entry A i).F l b r ≤ (entry A i).F x b y) :
    Cube.selectEnd b L (g.leftAt i b) = g.leftAt i b l ∧
    Cube.selectEnd b R (f.leftAt j b) = f.leftAt j b r := by
  have opt := h.coord l b r
  have rd := rec.reading i (rec.isOn.mpr hi)
  constructor
  · apply Cube.selectEnd_extreme hl
    intro t ht
    have u := best t ht r hr
    rw [rd,rd] at u
    have w := h.coord t b r
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at opt w ⊢ <;> omega
  · apply Cube.selectEnd_extreme hr
    intro t ht
    have u := best l hl t ht
    rw [rd,rd] at u
    have w := h.coord l b t
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at opt w ⊢ <;> omega

theorem center (rec : Records g A) (hi : On N i)
    (opt : ∀ b, optimal (site A i true) L R b) :
    f.center j R = 2*(g.w zero i : ℤ) - (n:ℤ)*p i - g.center i L := by
  obtain ⟨l,r,hl,hr,u⟩ := opt false
  obtain ⟨s,t,hs,ht,v⟩ := opt true
  obtain ⟨ul,ur⟩ := h.extremes rec hi (b:=false) hl hr (fun a ha b hb => u a ha b hb false)
  obtain ⟨vl,vr⟩ := h.extremes rec hi (b:=true) hs ht (fun a ha b hb => v a ha b hb true)
  have eq : (entry A i).F l false r = (entry A i).F s true t :=
    le_antisymm (u s hs t ht true) (v l hl r hr false)
  have rd := rec.reading i (rec.isOn.mpr hi)
  rw [rd,rd] at eq
  unfold Cube.center
  rw [ul,ur,vl,vr,h.coord l false r,h.coord s true t]
  simp only [Bool.false_eq_true,↓reduceIte]
  omega

theorem priority (rec : Records g A) (hi : On N i) (code : Wd m → ℕ)
    (opt : ∀ b, optimal (site A i true) L R b) :
    f.priority code j R L = g.priority code i L R := by
  unfold Cube.priority
  rw [h.period,h.phase,h.center rec hi opt]
  exact Priority.winner_inverse code (n:=n) (by rw [g.phase_length hi]) _ _

end ReflectedAt


namespace Records
variable (h : Records g A) (hf : Records f B)
    (geo : ∀ i, On N i → ReflectedAt g f i (N+1-i))
include h hf geo

theorem reflect_mirror :
    Descending.Mirror B A (fun i => N+1-i) zero true := by
  have places (i : ℕ) : live A i ↔ live B (N+1-i) := by
    rw [h.isOn,hf.isOn]
    unfold On
    omega
  refine ⟨places,?_,?_,?_,?_,?_⟩
  · intro i hi d
    have on := h.isOn.mp hi
    unfold On at on
    cases d <;> simp [Descending.next,swap] <;> omega
  · intro i
    by_cases hi : live A i
    · rw [h.period i hi,hf.period _ ((places i).mp hi),(geo i (h.isOn.mp hi)).period]
    · have no := mt (places i).mpr hi
      simp [entry,hi,no]
  · intro i hi d l s b
    have eq (u v : Bool) : (entry A i).F u s v = (entry B (N+1-i)).F v s u := by
      rw [h.reading _ hi,hf.reading _ ((places i).mp hi),(geo i (h.isOn.mp hi)).widths]
    cases d
    · exact eq b l
    · exact eq l b

  · intro i hi d l s b
    have eq (u v : Bool) : (entry A i).tag u s v = (entry B (N+1-i)).tag v s u := by
      apply Bool.eq_iff_iff.mpr
      rw [h.tags _ hi,hf.tags _ ((places i).mp hi)]
      exact (geo i (h.isOn.mp hi)).tags u s v
    cases d
    · exact eq b l
    · exact eq l b
  · intro i hi
    rw [h.boost _ hi,hf.boost _ ((places i).mp hi)]

theorem reflect_tie
    (tg : ∀ i, live A i → (entry A i).tie = g.priority code i)
    (tf : ∀ i, live B i → (entry B i).tie = f.priority code i) :
    Descending.Tie B A (fun i => N+1-i) zero true := by
  intro i hi L R opt
  have on := h.isOn.mp hi
  have hj := ((h.reflect_mirror hf geo).places i).mp hi
  dsimp only
  rw [tg _ hi,tf _ hj]
  simpa [Descending.Mirror.mask,zero,swap] using ((geo i on).priority h on code opt).symm

/-- The two independently computed selectors agree under reflection.
There is no restriction on the code, the rank or the parity of n. -/
theorem reflect_solve
    (tg : ∀ i, live A i → (entry A i).tie = g.priority code i)
    (tf : ∀ i, live B i → (entry B i).tie = f.priority code i) :
    ∀ i, On N i → Incoming.solve B n (N+1-i) = Incoming.solve A n i := by
  intro i hi
  exact (Incoming.mirror_local_transport (h.reflect_mirror hf geo) hf.force_valid h.force_valid
    (h.reflect_tie hf geo tg tf) i (h.isOn.mpr hi)).symm

end Records
end Burnside253.Paths.Track
end

-- Burnside253/TransportChangeOne
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.Track.Cube
open BurnsideOdd BurnsideOdd.Ind Geometry Windows LocalGeometry
open Descending (State Chain swap live)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {O Y : Config m} {p p' : ℕ → ℕ} {hn : 1 ≤ n} {x : State}
    (g : Cube T D hn N p O) (f : Cube T D hn N p' Y)

theorem leftAt_zero (hi : On N i) : g.leftAt i false false = 0 := by
  obtain ⟨L,U,R,a,S,X,G,Z,h,_,per,old,_,st,_,wd,_⟩ := (g.next (x:=zero) hi rfl).side
  have size := ((g.valid zero).before_seed hi (by rw [active_zero];simp)).1
  obtain ⟨e,b⟩ := Config.at_ready h old st per
  rw [g.start] at e b
  rw [wd,per] at size
  have pos := h.root.prim.length_pos
  have long : 21 ≤ n := by
    by_contra! bad
    have len := congrArg List.length h.eq
    rw [List.length_append,length_flatten_replicate] at len
    have := Nat.mul_le_mul_right a.length (show n ≤ 20 by omega)
    omega
  let P := (List.replicate 21 a).flatten
  have len : P.length = 21*a.length := length_flatten_replicate ..
  have pre : P <+: U := List.prefix_of_prefix_length_le (S41.pow_prefix_pow _ long)
    ⟨S,h.eq⟩ (by omega)
  have cut : L++P <+: (g.v zero).w := by
    obtain ⟨V,hv⟩ := pre
    rw [old,← hv]
    exact ⟨V++R,by simp only [List.append_assoc]⟩
  have eq : fromIndex zero i = zero := by ext j;simp [fromIndex,zero]
  have d := g.depth_eq hi cut (by
    rw [corr,eq,mul_inv_cancel,one_mul,e,b,Tower.cls_append];rfl)
  rw [leftAt,base_patch,coord,d,st,List.length_append,len,per]
  simp [zero]

/-- Only one displacement remains at every interior site. -/
theorem change_of_turn {S : Chain} (hf : Records f S)
    (base : g.v x = Y) (hi : live S i) (pos : 1 < i)
    (turn : f.leftAt i true false =
      g.leftAt i true (x (i-1)) - g.leftAt i false (x (i-1))) :
    g.changeAt f i (x i) (Descending.Mirror.mask S x i false) (g.coord x i) := by
  have on := hf.isOn.mp hi
  apply g.change_of_two f hf base hi
  intro b
  rw [g.actual_left on pos,show swap (x (i-1)) false = x (i-1) by cases x (i-1) <;> rfl]
  cases b <;> cases x i <;> simp [axis,swap,turn,f.leftAt_zero on]

end Burnside253.Paths.Track.Cube
end

-- Burnside253/AxisFront
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Independence from the part of the bit vector strictly to the
right. This also treats the first site, where there is no previous gate. -/
namespace Burnside253.Paths.Track.Cube
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State swap)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {O : Config m} {p : ℕ → ℕ} {hn : 1 ≤ n} {x y : State}
    (g : Cube T D hn N p O)

theorem corr_first (x : State) : g.corr x 1 = 1 := by
  have e : g.v (fromIndex x 1) = g.v x :=
    g.agree (fun _ h => ite_eq_left h.1)
  rw [corr,e,mul_inv_cancel]

theorem corr_before (hi : On N i) (agree : ∀ j, On N j → j < i → x j = y j) :
    g.corr x i = g.corr y i := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.1.ne'
  induction i with
  | zero => rw [g.corr_first,g.corr_first]
  | succ i ih =>
    have h : On N (i+1) := ⟨by omega,by have := hi.2;omega⟩
    have prev := ih h (fun j hj lt => agree j hj (by omega))
    have a := g.corr_next x h
    rw [prev,agree _ h (by omega),← g.corr_next y h] at a
    exact mul_left_cancel a

theorem corr_initial (_hi : On N i) (clean : ∀ j, On N j → j < i → x j = false) :
    g.corr x i = 1 := by
  have e : g.v (fromIndex x i) = g.v x := by
    apply g.agree
    intro j hj
    by_cases h : i ≤ j
    · exact ite_eq_left h
    · rw [fromIndex,ite_eq_right h,clean j hj (by omega)]
  rw [corr,e,mul_inv_cancel]

theorem pre_first (hi : On N 1) (x : State) :
    (g.v x).pre 1 = (g.v (patch 1 false (x 1) false)).pre 1 := by
  by_cases h : ∃ j ∈ active N x, 1 < j
  · obtain ⟨j,mj,lt⟩ := h
    obtain ⟨hj,b⟩ := mem_active.mp mj
    have z := g.next (x:=Function.update x j false) hj (Function.update_self ..)
    rw [Function.update_idem,← b,Function.update_eq_self] at z
    have keep := z.left _ hi lt
    have room := (g.valid (Function.update x j false)).leftRoom hi (j:=j)
      (by rw [active_minus];simp) lt
    have val := keep.take11 room
    rw [keep.same] at val
    have init := congrArg (List.take ((g.v x).s 1).start) val
    simp only [List.take_take,Nat.min_eq_left (Nat.le_add_right ..)] at init
    have same : (g.v x).pre 1 = (g.v (Function.update x j false)).pre 1 := by
      rw [Config.pre,Config.pre,keep.same];exact init.symm
    rw [same,pre_first hi (Function.update x j false),Function.update_of_ne (by omega : 1 ≠ j)]
  · have e : g.v x = g.v (patch 1 false (x 1) false) := by
      apply g.agree
      intro j hj
      by_cases eq : j = 1
      · simp [eq,patch]
      have bit : x j = false := by
        by_contra! k
        have := hj.1
        exact h ⟨j,mem_active.mpr ⟨hj,by cases a : x j <;> simp_all⟩,by omega⟩
      simp [patch,eq,bit]
    rw [e]
termination_by (active N x).card
decreasing_by
  rw [active_minus];exact Finset.card_erase_lt_of_mem mj

end Burnside253.Paths.Track.Cube
end

-- Burnside253/AxisPrefix
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! # The prefix at an arbitrary vertex in the old quotient

A cut in the interior of the marked span has two descriptions: following
the current periodic line from its actual left endpoint, or following
the old signed line to the retained cut after the turns on the left. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open Descending (State)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {O Y : Config m} {p : ℕ → ℕ} {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
local notation "cv" => T.toTower.cls k

namespace Config

theorem bar_length (bar : Square.Bar F Y.w (p i) (Y.s i)) :
    (Y.phase p i).length = p i := by
  have b := bar.bound
  have h := bar.1
  unfold Square.Span.stop at b
  rw [phase,List.length_take,List.length_drop]
  omega

theorem bar_letter (bar : Square.Bar F Y.w (p i) (Y.s i))
    {j : ℕ} (hj : j < (Y.s i).width) :
    Y.w[(Y.s i).start+j]? = pw (Y.phase p i) j := by
  have len := bar_length bar
  obtain ⟨big,y,_,py,run⟩ := bar
  have pos := y.pos
  have lt := Nat.mod_lt j (show 0 < p i by omega)
  rw [pw,len,phase,List.getElem?_take,ite_eq_left lt,List.getElem?_drop,
    run.at_pos _ (by omega) (by unfold Square.Span.stop;omega),
    run.at_pos _ (by omega) (by unfold Square.Span.stop;omega)]
  have z := periodic_add_mul y.periodic ((Y.s i).start+j%p i) (j/p i)
  rw [py, Nat.add_assoc,Nat.mod_add_div'] at z
  exact congrArg some z

theorem bar_walk (bar : Square.Bar F Y.w (p i) (Y.s i))
    {P : Wd m} (hp : P <+: Y.w) (lo : (Y.s i).start ≤ P.length)
    (up : P.length ≤ (Y.s i).stop) :
    cv P = cv (Y.pre i) *
      Priority.walk T (Y.phase p i) ((P.length - (Y.s i).start : ℕ) : ℤ) := by
  let M := P.drop (Y.s i).start
  have len : M.length = P.length - (Y.s i).start := List.length_drop
  have cut : P = Y.pre i ++ M := by
    have e := congrArg (List.take (Y.s i).start) (List.prefix_iff_eq_take.mp hp)
    rw [List.take_take,Nat.min_eq_left lo] at e
    rw [Config.pre,← e]
    exact (List.take_append_drop ..).symm
  have positive : 0 < (Y.phase p i).length := by rw [bar_length bar]; exact bar.pos
  have pref : M <+: (List.replicate M.length (Y.phase p i)).flatten := by
    apply prefix_pow_of_letters positive
    intro j hj
    have le : (Y.s i).start + j < P.length := by omega
    unfold Square.Span.stop at up
    unfold M
    rw [List.getElem?_drop,List.prefix_iff_eq_take.mp hp,List.getElem?_take,ite_eq_left le]
    exact bar_letter bar (by omega)
  rw [← len,Priority.walk_prefix T _ M.length _ (Nat.le_mul_of_pos_right _ positive),
    ← List.prefix_iff_eq_take.mp pref,← Tower.cls_append,← cut]

end Config
namespace Cube
variable (g : Cube T D hn N p O)

theorem vertex_rotate (hi : On N i) (x : State) :
    ((g.v x).phase p i).rotate (g.depth x i) = signedRoot (O.phase p i) (x i) := by
  have bar := (g.valid x).bar _ hi
  have len := Config.bar_length bar
  let a := signedRoot (O.phase p i) (x i)
  have al : a.length = p i := by
    unfold a signedRoot
    split <;> simp only [FreeGroup.invRev_length,g.phase_length hi]
  obtain ⟨⟨U,cut⟩,lo,up,_⟩ := (g.retained11 x hi).choose_spec
  unfold depth
  rw [dite_eq_left hi]
  generalize (g.retained11 x hi).choose = Q at cut lo up ⊢
  have e : (g.v x).w = Q ++ a ++ U := cut
  change _ = a
  apply List.ext_getElem (by rw [List.length_rotate,len,al])
  intro j h₁ h₂
  apply Option.some.inj
  have e' := at_middle Q a U h₂
  rw [← e] at e'
  rw [← List.getElem?_eq_getElem h₁,← List.getElem?_eq_getElem h₂,
    List.getElem?_rotate (by omega),← e']
  unfold Square.Span.stop at up
  have h := Config.bar_letter bar (j:=j+(Q.length-((g.v x).s i).start)) (by omega)
  rw [show ((g.v x).s i).start + (j+(Q.length-((g.v x).s i).start)) =
    Q.length+j by omega] at h
  exact h.symm

theorem vertex_phase (hi : On N i) (x : State) :
    (g.v x).phase p i = signedRoot (Priority.phase (O.phase p i) (g.coord x i)) (x i) := by
  have e := g.vertex_rotate hi x
  rw [← Priority.phase_nat] at e
  have h := congrArg (fun a => Priority.phase a (-(g.depth x i : ℤ))) e
  simp only [Priority.phase_add,add_neg_cancel] at h
  rw [show Priority.phase ((g.v x).phase p i) 0 = (g.v x).phase p i by simp [Priority.phase]] at h
  rw [h,coord]
  cases bit : x i <;> simp only [signedRoot,Bool.false_eq_true,↓reduceIte]
  · apply Priority.phase_mod
    rw [g.phase_length hi,sub_eq_neg_add,Int.add_mul_emod_self_right]
  rw [Priority.phase_neg,neg_neg]
  apply congrArg FreeGroup.invRev
  apply Priority.phase_mod
  rw [g.phase_length hi,Int.sub_mul_emod_self_right]

theorem offset_walk (hi : On N i) (x : State) :
    cv (offset (O.phase p i) (x i)) = Priority.walk T (O.phase p i) (g.coord x i) *
      Priority.walk T ((g.v x).phase p i) (g.depth x i) := by
  rw [g.vertex_phase hi x,offset,← Priority.walk_pow,coord]
  cases bit : x i <;> simp only [signedRoot,Bool.false_eq_true,↓reduceIte,
    FreeGroup.invRev_length,g.phase_length hi,Nat.cast_ofNat]
  · rw [← Priority.walk_add,sub_add_cancel]
  · rw [Priority.walk_inv,Priority.walk_inv,← Priority.walk_add]
    congr 1
    omega

/-- The signed displacement of the beginning of a mark is measured
from its original prefix, after multiplying by all corrections on the left. -/
theorem pre_walk (hi : On N i) (x : State) :
    cv ((g.v x).pre i) =
      g.corr x i * cv (O.pre i) * Priority.walk T (O.phase p i) (g.coord x i) := by
  obtain ⟨cut,lo,up,val⟩ := (g.retained11 x hi).choose_spec
  have eq := Config.bar_walk (T:=T) ((g.valid x).bar _ hi) cut.prefix lo
    (le_trans (Nat.le_add_right _ _) up)
  have depth_eq : g.depth x i =
      (g.retained11 x hi).choose.length - ((g.v x).s i).start := by
    exact g.depth_eq hi cut.prefix val
  rw [← depth_eq] at eq
  have last := eq.symm.trans val
  rw [g.offset_walk hi x,← mul_assoc] at last
  exact mul_right_cancel last

end Cube
end Burnside253.Paths.Track
end
