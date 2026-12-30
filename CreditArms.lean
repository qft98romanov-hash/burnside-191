module
public import PriceArms
public import Stage23
public import Stage27
public import Stage28

@[expose] public section

-- Burnside253/FastLongCredit
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Long complementary pieces. When the new reading ends in the
complement, it can use either a protected prefix or the fixed word's
right correction. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G : Wd m} {I : Span}

set_option maxHeartbeats 800000 in
private theorem long_numbers {Z : Prop} {N h g d P Q u B D s w e : ℕ}
    (pos : 0<e) (lb : 191*p ≤ N)
    (eq : h+g+u+d=N+P+Q) (yb : Q+B=u+D) (dich : B=0 ∨ D=0)
    (ox : P < d+2*p) (oy : Q < u+2*p) (_low : B ≤ 10*p)
    (reach : s ≤ h) (cap : w ≤ s+21*p)
    (ex : w+72*p=N+e)
    (price : (s ≤ g+13*p ∧ (s ≤ g+p ∨ Z)) ∨
      (h ≤ g+24*p ∧ (h ≤ g+12*p ∨ Z) ∧ (2*w ≤ 2*s+31*p ∨ (w ≤ s+16*p ∧ N < w+71*p) ∨ w < h+B+11*p))) :
    e ≤ 7*p ∧ Z ∧ d+e+1 ≤ P+11*p := by
  have bound := price.imp (fun h => h.1) (fun h => And.intro h.1 h.2.2)
  have fin : e ≤ 7*p ∧ d+e+1 ≤ P+11*p := by
    rcases bound with short|⟨long,far|⟨_,_⟩|near⟩ <;> rcases dich with v|v <;> omega
  refine ⟨fin.1,?_,fin.2⟩
  rcases price with ⟨_,h⟩|⟨_,h,far|⟨_,_⟩|near⟩ <;> rcases h with h|h
  all_goals first | exact h | rcases dich with v|v <;> omega

def LongPay (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n)
    (X : Wd m) (p i w : ℕ) : Prop :=
  w+65*p ≤ n*p ∧ PriorSmall (nextRoots T hn) X p i ∧
    FirstCredit T (withRoots T) X p i (w+72*p-n*p+2)

theorem long_credit_side (mix : Mix T) {I' : Span} {s e w : ℕ} (lb : 191 ≤ n)
    (h : Square.Side T (withRoots T) p A Y I I')
    (last : L.length ≤ I.stop) (small : 2*I.width ≤ (n+28)*p) (eqS : L.length = I.start+s)
    (cap : w ≤ s+21*p) (ex : w+72*p=n*p+e) (pos : 0<e)
    (cost : (s ≤ I'.width+13*p ∧ (s ≤ I'.width+p ∨ PriorSmall (nextRoots T hn) A p I.start)) ∨
      (I.width ≤ I'.width+24*p ∧ (I.width ≤ I'.width+12*p ∨ PriorSmall (nextRoots T hn) A p I.start) ∧
        (2*s+31*p<2*w → (s+16*p<w ∨ w+71*p≤n*p) → ¬RecoveredZero T A L I.start p (2*(w-s-11*p))))) :
    LongPay T hn A p I.start w := by
  obtain ⟨F,H,R,a,S,X,G,V,t,c,rfl,rfl,_,lf,_,hu,hg⟩ := h
  have corr := c
  obtain ⟨hm,L',d₁,d₂,d₃,W,e₁,e₂,e₃,R',P,Q,cut,hp,hq,rfl⟩ := c
  obtain ⟨sd,se,lp,lq,_,fr⟩ := t.margins rfl cut hp hq hm
  obtain ⟨ox,oy⟩ := t.margins8 mix (by omega) rfl cut hp hq hm
  have eq : H++invRev e₁++invRev W++invRev d₂ = (List.replicate n a).flatten := by
    rw [← t.eq,← FreeGroup.invRev_invRev (L₁:=S)]
    simp only [cut.hv,FreeGroup.invRev_append,List.append_assoc]
  have len := congrArg List.length eq
  unfold Span.stop at last
  rw [lf] at last eqS cost ⊢
  rw [hu] at last cost small
  rw [Nat.add_mul] at small
  rw [hg] at cost
  simp only [List.length_append,FreeGroup.invRev_length,length_flatten_replicate]
    at len
  have ample := Nat.mul_le_mul_right a.length (show 191 ≤ n by omega)
  have base : d₂++W++(e₁++invRev H) = (List.replicate n (invRev a)).flatten := by
    rw [←S41.invRev_pow,← t.eq,FreeGroup.invRev_append,cut.hv,List.append_assoc _ e₁]
  have bigW := (t.margins rfl cut hp hq hm).2.2.2.2.1
  obtain ⟨b,hb,fb⟩ := hm.1
  obtain ⟨N,_,suff,_⟩ := align t.pos (t.root.inverse le_rfl) ((at_root rfl t.pos).mp hb)
    base (by rw [FreeGroup.invRev_length];omega) fb
  have se1 := (List.prefix_append e₁ (invRev H)).trans (List.prefix_append _
    (List.replicate N (invRev a)).flatten)
  obtain ⟨Y,B,D,hB,hD,short⟩ : ∃ Y B D : Wd m, Y++B=e₁ ∧ Y++D=Q ∧
      (B=[] ∨ D=[]) := by
    rcases le_total e₁.length Q.length with l|l
    · obtain ⟨D,hD⟩ := List.prefix_of_prefix_length_le se1 suff l
      exact ⟨e₁,[],D,List.append_nil _,hD,.inl rfl⟩
    · obtain ⟨B,hB⟩ := List.prefix_of_prefix_length_le suff se1 l
      exact ⟨Q,B,[],hB,List.append_nil _,.inr rfl⟩
  have sz := congrArg List.length hD
  have sz' := congrArg List.length hB
  rw [List.length_append] at sz sz'
  have dich : B.length = 0 ∨ D.length = 0 := by
    rcases short with rfl|rfl <;> simp

  have tight : ¬RecoveredZero T (F++H++R) L F.length a.length (2*(w-s-11*a.length)) →
      w < H.length+B.length+11*a.length := by
    intro fail
    by_contra! low
    apply fail
    refine ⟨F,H,R,invRev B,invRev (W++Y),L'++d₃,D++V,a,rfl,le_rfl,?_,?_,?_,t.root,rfl,?_,?_,?_,?_⟩
    · rwa [List.length_append]
    · rw [List.length_append,FreeGroup.invRev_length];omega
    · rw [FreeGroup.invRev_length,List.length_append];omega
    · refine ⟨invRev d₂,?_⟩
      rw [← hB] at eq
      simpa only [FreeGroup.invRev_append,List.append_assoc] using eq
    · rw [FreeGroup.invRev_invRev]
      have hh := cut.hres
      change (setData T (withRoots T)).can k _ = _ at hh
      rw [setData_can_of_le T (withRoots T) le_rfl,List.append_assoc _ e₃,hq,← hD] at hh
      have hh' := T.toTower.can_mem k le_rfl (F++invRev S++R)
      rw [hh] at hh'
      simpa only [List.append_assoc] using hh'
    · have et := (setData T (withRoots T)).toTower.triAt_cls (i:=k) cut.triE
      have j : oldClass T (invRev e₁) * oldClass T (e₃++R') = oldClass T R := by
        unfold oldClass
        rw [cut.hR,Tower.cls_invRev,Tower.cls_append,Tower.cls_append,← et]
        group
      rw [hq,← hD,List.append_assoc,← hB,FreeGroup.invRev_append] at j
      unfold oldClass at *
      rw [Tower.cls_append,Tower.cls_invRev _ _ Y,Tower.cls_append, mul_assoc,inv_mul_cancel_left] at j
      exact j
    · rw [FreeGroup.invRev_invRev]
      refine ⟨[],⟨_,List.nil_append _⟩,rfl,?_⟩
      rw [List.append_nil]
      apply Sec72.fracPower_infix fr
      exact ⟨P,D,by simp only [List.append_assoc,hD]⟩

  have bsmall : B.length ≤ 10*a.length := by omega
  obtain ⟨bound,high,credit⟩ := long_numbers (h:=H.length) (p:=a.length)
    (g:=(P++W++Q).length) (d:=d₂.length) (P:=P.length) (Q:=Q.length)
    (u:=e₁.length) (B:=B.length) (D:=D.length) (Z:=PriorSmall (nextRoots T hn) (F++H++R) a.length F.length)
    pos ample (by simp only [List.length_append];omega) (by omega) dich ox oy
    bsmall (by omega) cap ex (cost.imp id (fun h => ⟨h.1,h.2.1,
       or_iff_not_imp_left.mpr (fun bad => or_iff_not_imp_left.mpr
         (fun fee => tight (h.2.2 (lt_of_not_ge bad) (by omega))))⟩))
  refine ⟨by omega,high,?_⟩
  apply credit_of_first t rfl corr
  have first := first_size t rfl cut hp hq hm
  omega

end Burnside253.Paths.WindowTurn
end

-- Burnside253/FastSecure
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
variable {m n k : ℕ}

def Locked (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n)
    (L : Wd m) (p d : ℕ) : Prop :=
  ∃ X I J Y, L <+: X ∧ X ∈ Decided.fixedWords T ∧ Square.Bar (nextRoots T hn) X p I ∧
    Square.Side T (withRoots T) p X Y I J ∧ I.start+d ≤ L.length ∧ L.length ≤ I.stop ∧
    L.length-I.start ≤ J.width+13*p ∧
    (L.length-I.start ≤ J.width+p ∨ PriorSmall (nextRoots T hn) X p I.start)

def Protected (T : TowerFull m n 10 0 (k : ℕ∞)) (L : Wd m) : Prop :=
  ∀ {hn : 1 ≤ n} {a x Z P b Y : Wd m},
    Selection.Root T k a → FracPower a x → L = P++Z++x →
    Fits (nextRoots T hn).set 20 Z → Selection.Root T k b → b.length < a.length →
    Y <:+ P → FracPower b Y → 93*b.length ≤ Y.length → Locked T hn P b.length Y.length

end Burnside253.Paths.WindowTurn
end

-- Burnside253/FastMirror
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Reflection of a short complementary turn. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {P Q a U V : Wd m}

def Ends211 (T : TowerFull m n 10 0 (k : ℕ∞)) (P U Q a : Wd m) : Prop :=
  ∃ A B x y, A ∈ Decided.fixedWords T ∧ B ∈ Decided.fixedWords T ∧
    P++x <+: A ∧ y++Q <:+ B ∧ x <+: U ∧ y <:+ U ∧
    24*a.length ≤ x.length ∧ 24*a.length ≤ y.length

theorem mirror211 [Burnside253.Paths.Hub.Stable T] (lb : 191 ≤ n) (ends : Ends211 T P U Q a)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (_pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (room : n*a.length+2 < U.length+31*a.length)
    (eq : U++invRev V = (List.replicate n a).flatten) :
    ∃ (i' : ℕ) (b : Wd m),
      Ends211 T (invRev Q) (invRev U) (invRev P) b ∧
      Selection.Root T k b ∧ invRev Q++invRev U++invRev P ∈ T.Can k ∧
      ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc
        (invRev Q) (invRev U) (invRev P) ∧
      invRev U <+: (List.replicate i' b).flatten ∧
      n*b.length ≤ (invRev U).length+72*b.length ∧
      n*b.length+2 < (invRev U).length+31*b.length ∧
      invRev U++invRev (invRev V) = (List.replicate n b).flatten ∧
      T.can k (invRev Q++invRev V++invRev P) = invRev (T.can k (P++V++Q)) := by
  let b := (invRev a).rotate V.length
  have pos : 1 ≤ n := by omega
  have hit : Selection.Root T k b := (rt.inverse le_rfl).rotate pos le_rfl _
  have per : b.length=a.length := by simp [b]
  have rev : invRev U++V=(List.replicate n b).flatten := by
    rw [show b=(invRev a).rotate V.length by rfl,
       ←L515.pow_rotate (rt.inverse le_rfl).prim.length_pos,←S41.invRev_pow,←eq,
       FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.rotate_append_length_eq]
  refine ⟨n,b,?_,hit,?_,reverse_occ pos rfl occ,⟨V,rev⟩,?_,?_,?_,?_⟩
  · obtain ⟨A,B,x,y,ha,hb,px,yq,xu,yu,bx,by'⟩ := ends
    refine ⟨invRev B,invRev A,invRev y,invRev x,fixed_rev227 (by omega) hb,
      fixed_rev227 (by omega) ha,?_,?_,prefix_invRev_of_suffix yu,
      S71d.invRev_suffix_of_prefix xu,?_,?_⟩
    · simpa only [FreeGroup.invRev_append] using prefix_invRev_of_suffix yq
    · simpa only [FreeGroup.invRev_append] using S71d.invRev_suffix_of_prefix px
    · rwa [FreeGroup.invRev_length,per]
    · rwa [FreeGroup.invRev_length,per]
  · simpa only [FreeGroup.invRev_append,List.append_assoc] using T.invRev_mem_can le_rfl can
  · rwa [FreeGroup.invRev_length,per]
  · rwa [FreeGroup.invRev_length,per]
  · rwa [FreeGroup.invRev_invRev]
  · rw [←T.ih7 k le_rfl]
    simp only [FreeGroup.invRev_append,List.append_assoc]

theorem mirror209 [Burnside253.Paths.Hub.Stable T] (lb : 191 ≤ n) (ends : Ends211 T P U Q a)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (room : n*a.length+2 < U.length+31*a.length)
    (hv : TurnCompl n a U V) :
    ∃ (i' : ℕ) (b : Wd m),
      Ends211 T (invRev Q) (invRev U) (invRev P) b ∧
      Selection.Root T k b ∧ invRev Q++invRev U++invRev P ∈ T.Can k ∧
      ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc
        (invRev Q) (invRev U) (invRev P) ∧
      invRev U <+: (List.replicate i' b).flatten ∧
      n*b.length ≤ (invRev U).length+72*b.length ∧
      n*b.length+2 < (invRev U).length+31*b.length ∧
      b.length = a.length ∧ TurnCompl n b (invRev U) (invRev V) ∧
      T.can k (invRev Q++invRev V++invRev P) = invRev (T.can k (P++V++Q)) := by
  rcases hv with eq|eq
  · obtain ⟨j,b,t,h,c,o,p,l,r,f,e⟩ := mirror211 lb ends rt can occ pre long room eq
    have l₁ := congrArg List.length eq
    have l₂ := congrArg List.length f
    simp only [List.length_append,length_flatten_replicate,FreeGroup.invRev_length] at l₁ l₂
    exact ⟨j,b,t,h,c,o,p,l,r,Nat.eq_of_mul_eq_mul_left (by omega : 0<n) (by omega),.inl f,e⟩
  obtain ⟨Z,hZ⟩ := pre
  let b := (invRev a).rotate Z.length
  have pos : 1 ≤ n := by omega
  have hit : Selection.Root T k b := (rt.inverse le_rfl).rotate pos le_rfl _
  have per : b.length=a.length := by simp [b]
  have rev : invRev U++invRev Z=(List.replicate i b).flatten := by
    rw [show b=(invRev a).rotate Z.length by rfl,
        ←L515.pow_rotate (rt.inverse le_rfl).prim.length_pos,←S41.invRev_pow,←hZ,
        FreeGroup.invRev_append,←FreeGroup.invRev_length (L₁:=Z),List.rotate_append_length_eq]
  have vv : V <+: (List.replicate i a).flatten := by
    obtain ⟨W,h⟩ := (show U <+: _ from ⟨_,hZ⟩).trans (TowerFull.pow_prefix_le (Nat.le_add_left i n))
    rw [eq,flatten_replicate_add,List.append_assoc] at h
    exact ⟨W,List.append_cancel_left h⟩
  have len := congrArg List.length eq
  rw [List.length_append,length_flatten_replicate] at len
  have vs := S71d.invRev_suffix_of_prefix (List.prefix_of_prefix_length_le vv
    (show U <+: _ from ⟨_,hZ⟩) (by omega))
  have front := S44b.prefix_pow_comparable (List.prefix_refl (List.replicate n b).flatten)
    (show invRev U <+: _ from ⟨_,rev⟩) (by rw [length_flatten_replicate,FreeGroup.invRev_length,per];omega)
  obtain ⟨J,hJ⟩ := front
  have same : J=invRev V := by
    have l := congrArg List.length hJ
    rw [List.length_append,length_flatten_replicate,per,FreeGroup.invRev_length] at l
    exact (List.suffix_of_suffix_length_le (show J <:+ invRev U from ⟨_,hJ⟩) vs
      (by rw [FreeGroup.invRev_length];omega)).eq_of_length (by rw [FreeGroup.invRev_length];omega)
  refine ⟨i,b,?_,hit,?_,reverse_occ pos rfl occ,⟨_,rev⟩,?_,?_,per,.inr (by rw [←same,hJ]),?_⟩
  · obtain ⟨A,B,x,y,ha,hb,px,yq,xu,yu,bx,by'⟩ := ends
    refine ⟨invRev B,invRev A,invRev y,invRev x,fixed_rev227 (by omega) hb,
      fixed_rev227 (by omega) ha,?_,?_,prefix_invRev_of_suffix yu,
      S71d.invRev_suffix_of_prefix xu,?_,?_⟩
    · simpa only [FreeGroup.invRev_append] using prefix_invRev_of_suffix yq
    · simpa only [FreeGroup.invRev_append] using S71d.invRev_suffix_of_prefix px
    · rwa [FreeGroup.invRev_length,per]
    · rwa [FreeGroup.invRev_length,per]
  · simpa only [FreeGroup.invRev_append,List.append_assoc] using T.invRev_mem_can le_rfl can
  · rwa [FreeGroup.invRev_length,per]
  · rwa [FreeGroup.invRev_length,per]
  · rw [←T.ih7 k le_rfl]
    simp only [FreeGroup.invRev_append,List.append_assoc]

end Burnside253.Paths.WindowTurn
end

-- Burnside253/FastDense
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A current stream containing more than ten periods of a shorter
current stream has a dense set of separators. Every three periods
contain one of these separators in its entirety. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {a b U W X : Wd m}

def Dense (T : TowerFull m n 10 0 (k : ℕ∞)) (a : Wd m) : Prop :=
  ∃ b U, Selection.Root T k b ∧ 9*b.length < a.length ∧ 10*b.length < U.length ∧
    FracPower a U ∧ FracPower b U

theorem Dense.flip (dense : Dense T a) : Dense T (invRev a) := by
  obtain ⟨v,P,hv,small,wide,fp,fv⟩ := dense
  exact ⟨invRev v,invRev P,hv.inverse le_rfl,
    by rwa [FreeGroup.invRev_length,FreeGroup.invRev_length],
    by rwa [FreeGroup.invRev_length,FreeGroup.invRev_length],
    fracPower_invRev fp,fracPower_invRev fv⟩

theorem Dense.extract (dense : Dense T a) (ha : Selection.Root T k a)
    (fr : FracPower a W) (large : 5*a.length ≤ 2*W.length) :
    ∃ v P, Selection.Root T k v ∧ 9*v.length < a.length ∧
      10*v.length < P.length ∧ P <:+: W ∧ FracPower v P := by
  obtain ⟨v,U,hv,small,wide,fp,fv⟩ := dense
  let d := 10*v.length+1
  obtain ⟨P,f,g,len⟩ := seam_factor (d:=d) ha.prim fp fr (by unfold d;omega)
    (by unfold d;omega) (by unfold d;omega)
  exact ⟨_,_,hv,small,by unfold d at len;omega,g,Sec72.fracPower_infix fv f⟩

theorem Dense.short (dense : Dense T a) (hn : 1 ≤ n)
    (ha : Selection.Root T k a) (fr : FracPower a W)
    (fit : Fits (nextRoots T hn).set 20 W) : 2*W.length ≤ 5*a.length := by
  by_contra! bad
  obtain ⟨v,P,hv,_,wide,sub,fv⟩ := dense.extract ha fr (by omega)
  have := fit v hv P sub fv
  omega

theorem Dense.other (dense : Dense T a) (hn : 1 ≤ n)
    (ha : Selection.Root T k a) (fr : FracPower a W)
    (hb : Selection.Root T k b) (fb : FracPower b W)
    (ne : b.length ≠ a.length) : W.length ≤ 3*a.length := by
  by_contra! bad
  have large : 2*a.length < b.length := by
    by_contra! le
    obtain ⟨L,occ⟩ := fb
    obtain ⟨j,r,eq⟩ := S72.fw_power ha.prim (List.length_pos_iff.mp hb.prim.length_pos)
      fr occ (by omega)
    have := hb.prim _ _ eq
    rw [this,S41.pow_one] at eq
    apply ne
    rw [eq,List.length_rotate]
  obtain ⟨v,P,hv,small,wide,sub,fv⟩ := dense.extract ha fr (by omega)
  obtain ⟨d,sp⟩ := S44.rot_pow_prefix (k:=10) hv.prim.length_pos fv wide.le
  have sb := Sec72.fracPower_infix fb (sp.isInfix.trans sub)
  obtain ⟨e,cyc⟩ := S41.fracPower_cycle sb
    (by rw [length_flatten_replicate,List.length_rotate];omega)
  exact (hv.rotate hn le_rfl d).excludes hb ⟨e,cyc.isInfix⟩

theorem Dense.thin (dense : Dense T a) (hn : 1 ≤ n) (ha : Selection.Root T k a)
    (j : ℕ) (l r : ℕ) (rd : Reads X (lineOf a ha.prim j) l r)
    (side : Geometry.Side (nextRoots T hn).family X l r) : r ≤ l+4*a.length := by
  let H := X.take l
  let W := (X.drop l).take (r-l)
  let K := (X.drop l).drop (r-l)
  have word : H++W++K = X := by
    unfold H W K
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  have len := rd.order
  have endp := rd.bound
  have hh : H.length=l := by unfold H;rw [List.length_take];omega
  have ww : W.length=r-l := by unfold W;rw [List.length_take,List.length_drop];omega
  have fr : FracPower a W := by
    apply (frac_iff ha.prim H W K).mpr
    rw [word,hh,ww,Nat.add_sub_of_le len]
    exact ⟨j,rd⟩
  by_contra! bad
  obtain ⟨v,P,hv,_,wide,⟨L,R,e⟩,fv⟩ := dense.extract ha fr (by omega)
  have w : H++L++P++(R++K) = X := by
    rw [←word,←e];simp only [List.append_assoc]
  have size := congrArg List.length e
  simp only [List.length_append] at size
  obtain ⟨t,see⟩ := (frac_iff hv.prim (H++L) P (R++K)).mp fv
  rw [w,List.length_append] at see
  have cy : (nextRoots T hn).family.current (lineOf v hv.prim t) := ⟨v,hv,t,rfl⟩
  have cost := side.bound cy see (by omega) (by omega)
  change _ < _ + 10*v.length at cost
  omega

end Burnside253.Paths.WindowTurn
end

-- Burnside253/FastBridge
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G C S : Wd m} {I I' : Span}


/-- Six copies can occur at another rank-compatible period within the
common prefix. The outer period need occur only twice. -/
theorem splice_hidden [Splice6 T] (hn : 1 ≤ n) (rb : Selection.Root T k b)
    (f : FracPower b H) (sub : H <:+: X) (size : 6*b.length ≤ H.length)
    (left : L++X++R ∈ T.Can k) (right : P++X++Q ∈ T.Can k) : L++X++Q ∈ T.Can k := by
  obtain ⟨t,pre⟩ := S44.rot_pow_prefix rb.prim.length_pos f size
  obtain ⟨M,N,eq⟩ := pre.isInfix.trans sub
  have rt := rb.rotate hn le_rfl t
  obtain ⟨Z,old,inc⟩ := rt.long
  have ten_sub : ten (b.rotate t) <:+: Z :=
    (TowerFull.pow_prefix_le (a:=b.rotate t) (show 10 ≤ 10*n by omega)).isInfix.trans inc
  rw [←eq] at left right ⊢
  simp only [List.append_assoc] at left right ⊢
  simpa only [joinAt,List.append_assoc] using Splice6.get (T:=T)
    (L:=L++M) (R:=N++R) (P:=P++M) (Q:=N++Q) rt.prim rt.red rt.fresh old ten_sub
    (by simpa only [joinAt,List.append_assoc] using left)
    (by simpa only [joinAt,List.append_assoc] using right)

theorem arc209 [Splice6 T] {C S : Wd m}
    (lb : 191 ≤ n) (rt : Selection.Root T k a)
    (can : P++R ∈ T.Can k) (word : P++U++Q ∈ T.Can k)
    (large : 10*a.length ≤ U.length)
    (cl : oldClass T Z * oldClass T C = oldClass T D)
    (pre : X <+: R) (xu : X <+: U) (big : 6*a.length ≤ X.length)
    (eq : U++invRev (C++G++E) = (List.replicate n a).flatten)
    (ex : L++D++G++S ∈ T.Can k) (len : 11*a.length ≤ G.length)
    (sub : H <+: G) (_rb : Selection.Root T k b) (_fb : FracPower b H)
    (_longH : 11*b.length < 2*H.length) (_lt : b.length < a.length) : Bridge213 T a.length Z R D H := by
  have hn : 1 ≤ n := by omega
  have fu : FracPower a U := ⟨n,(show U <+: _ from ⟨_,eq⟩).isInfix⟩
  have subpow := Sec72.fracPower_infix fu xu.isInfix
  obtain ⟨J,ej⟩ := show X <+: R from pre
  obtain ⟨F,hF⟩ := show X <+: U from xu
  have ext : P++(List.replicate n a).flatten++R ∈ T.Can k := by
    obtain ⟨S,hS⟩ := S44b.prefix_pow_comparable (List.prefix_refl (List.replicate 10 a).flatten)
      (show U <+: (List.replicate n a).flatten from ⟨_,eq⟩)
      (by rw [length_flatten_replicate];omega)
    have base := word
    rw [← hS,←List.append_assoc P,List.append_assoc _ S] at base
    have amp := T.ih11 k le_rfl a P (S++Q) P (S++Q) rt.prim rt.red rt.fresh base base (n+10) (by omega)
    rw [flatten_replicate_add,←List.append_assoc P,←List.append_assoc _ S,List.append_assoc _ (List.replicate 10 a).flatten S,hS,
      ← hF,←List.append_assoc _ X,List.append_assoc _ F] at amp
    rw [←ej,←List.append_assoc] at can ⊢
    exact splice_hidden hn rt subpow (List.infix_refl _) big amp can
  have old : P++U++invRev E++invRev G++(invRev C++R) ∈ T.Can k := by
    rw [← eq,FreeGroup.invRev_append,FreeGroup.invRev_append] at ext
    simpa only [List.append_assoc] using ext
  have other := T.invRev_mem_can le_rfl ex
  simp only [FreeGroup.invRev_append] at other
  have subG : FracPower a (invRev G) :=
    ⟨n,U++invRev E,invRev C,by rw [←eq,FreeGroup.invRev_append,FreeGroup.invRev_append];simp only [List.append_assoc]⟩
  have mixed := mix_ten hn rt subG (by rw [FreeGroup.invRev_length];omega) old
    (show invRev S++invRev G++(invRev D++invRev L) ∈ T.Can k by
      simpa only [List.append_assoc] using other)
  obtain ⟨T'',h⟩ := sub
  refine ⟨C,P++U++invRev E++invRev T'',X,invRev a,invRev L,cl,?_,?_,pre,by omega,rt.inverse le_rfl,
    FreeGroup.invRev_length,?_⟩
  · rw [← h,FreeGroup.invRev_append] at old
    simpa only [List.append_assoc] using old
  · rw [← h,FreeGroup.invRev_append] at mixed
    simpa only [List.append_assoc] using mixed
  · obtain ⟨F,f⟩ := xu
    refine ⟨n+n,C++G++E++invRev F,T''++E++invRev U,?_⟩
    rw [flatten_replicate_add,← S41.invRev_pow,← eq,← f,← h]
    simp only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]

end Burnside253.Paths.WindowTurn
end
