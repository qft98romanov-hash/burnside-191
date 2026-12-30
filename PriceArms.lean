module
public import Stage28

@[expose] public section

-- Burnside253/ShiftPrice
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G : Wd m} {I : Span}

/-- Measure the excess relative to 191 periods. For an odd exponent
`n = 191 + 2 * δ`, translating the origin by `δ` absorbs the additional
`2 * δ` periods in the width comparison. -/
def LeftExcess (T : TowerFull m n 10 0 (k : ℕ∞)) (F R a S H B : Wd m) (α : ℕ) : Prop :=
  ∃ X Y L' d₁ d₂ d₃ V e₁ e₂ e₃ R' P Q : Wd m,
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 F R (invRev S) L' d₁ d₂ d₃ V e₁ e₂ e₃ R' ∧
    L'++d₃=X++P ∧ e₃++R'=Q++Y ∧
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc X (P++V++Q) Y ∧
    2*H.length+B.length+d₂.length ≤ 191*a.length+P.length+2*α*a.length

/-- For the first product the origin is translated by `α` complete periods.
If the short window misses, the end cut carries an additional nine periods. -/
def NearPay (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop :=
  ∀ {F H R a S U b B E : Wd m},
    Ready T (withRoots T) F H R a S →
    H++B++U++E <+: (List.replicate n a).flatten →
    109*a.length < H.length+B.length+U.length →
    119*a.length < H.length+B.length+U.length+E.length →
    Selection.Root T k b → a.length < b.length →
    ClosedArm T (F++H++R) (F++(H++B)) U b E →
    6*a.length < U.length → U.length < 11*a.length → B.length < 10*a.length →
    ((∃ α : ℕ, 110*a.length+α*a.length < H.length+B.length+U.length ∧
      (H.length ≤ 92*a.length+α*a.length ∨ LeftExcess T F R a S H B α)) ∨
     (9*a.length ≤ E.length ∧ (H.length ≤ 93*a.length ∨ 10*a.length < U.length ∨ LeftExcess T F R a S H B 0))) → False

def ReadAt (T : TowerFull m n 10 0 (k : ℕ∞)) (A : Wd m) (p i s w : ℕ) : Prop :=
  ∀ {F H R a S : Wd m}, Ready T (withRoots T) F H R a S → F++H++R=A →
    F.length=i → a.length=p → i+s ≤ F.length+H.length →
    ∃ (C W b E : Wd m), C++W++E <+: (List.replicate n a).flatten ∧ 109*p < C.length+W.length ∧
      w=C.length+W.length+E.length ∧ E.length ≤ 10*p ∧ Selection.Root T k b ∧ p < b.length ∧
      FracPower b W ∧ LongArm T (F++H++R) (F++C) W b E ∧ C.length ≤ s+10*p

def Margin (n p w : ℕ) : Prop := ∀ k : ℕ, k ≤ 65 → w+k*p ≤ n*p

set_option maxHeartbeats 1200000 in
private theorem credit_bounds {h g d P Q u B D s w e : ℕ}
    (pos : 0<e) (lb : 191*p ≤ n*p)
    (eq : h+g+u+d=n*p+P+Q) (yb : Q+B=u+D) (dich : B=0 ∨ D=0)
    (dsmall : d<10*p) (ox : P < d+2*p) (oy : Q < u+2*p)
    (tighten : s+21*p<w → p<q → 76*p < g → 0<B →
      (126*p < w ∧ h ≤ g+12*p ∧ n*p<w+65*p ∨ h ≤ g ∨ P+11*p ≤ d+e ∧ h ≤ g+12*p) → False)
    (reach : s ≤ h) (cap : w ≤ s+31*p)
    (ex : w+72*p=n*p+e)
    (price : (if p<q then h else s) ≤ g+12*p)
    (guard : s+21*p<w → p≠q ∧ (q<p → w ≤ s+22*p) ∧ w < h+B+21*p) :
    Margin n p w ∧ g < (if p<q then h else s) ∧ d+e+1 ≤ P+11*p := by
  have result : w+65*p ≤ n*p ∧ g < (if p<q then h else s) ∧ d+e+1 ≤ P+11*p := by
    by_cases big : s+21*p<w
    swap
    · split at price <;> split <;> omega
    obtain ⟨ne,small,less⟩ := guard big
    by_cases lt : p<q
    swap
    · rw [ite_eq_right lt] at price ⊢
      have := small (by omega)
      rcases dich with z|z <;> omega
    rw [ite_eq_left lt] at price ⊢
    have lower : 76*p < g := by omega
    rcases dich with z|z
    · omega
    by_cases bz : 0<B
    swap
    · omega
    have reject := tighten big lt lower bz
    refine ⟨?_,?_,?_⟩
    · by_contra! fail
      exact reject (.inl (by omega))
    · by_contra! fail
      exact reject (.inr (.inl (by omega)))
    by_contra! fail
    exact reject (.inr (.inr (by omega)))
  refine ⟨?_,result.2⟩
  intro k hk
  have := Nat.mul_le_mul_right p hk
  omega

set_option maxHeartbeats 8000000 in
theorem credit_side [Splice6 T] (mix : Mix T) {I' : Span} {s e w : ℕ} (lb : 191 ≤ n) (odd : n%2=1)
    (h : Square.Side T (withRoots T) p A Y I I')
    (last : L.length ≤ I.stop) (small : 2*I.width ≤ (n+28)*p)
    (eqS : L.length = I.start+s) (cap : w ≤ s+31*p)
    (ex : w+72*p=n*p+e) (pos : 0<e)
    (approx : (if p<q then I.width else s) ≤ I'.width+12*p ∧
      ((if p<q then I.width else s) ≤ I'.width ∨ PriorSmall (nextRoots T hn) A p I.start))
    (nearPay : NearPay T) (cover : s+21*p<w → p<q → ReadAt T A p I.start s w)
    (guard : s+21*p<w → p≠q ∧ (q<p → w ≤ s+22*p) ∧ ¬RecoveredZero T A L I.start p (2*(w-s-21*p))) :
    Margin n p w ∧ PriorSmall (nextRoots T hn) A p I.start ∧
      FirstCredit T (withRoots T) A p I.start (e+2) := by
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
  rw [lf] at last eqS guard cover ⊢
  rw [hu] at last small approx
  rw [hg,lf] at approx
  simp only [List.length_append,FreeGroup.invRev_length,length_flatten_replicate,Nat.add_mul]
    at small len
  have ample := Nat.mul_le_mul_right a.length (show 191 ≤ n by omega)
  have base : d₂++W++(e₁++invRev H) = (List.replicate n (invRev a)).flatten := by
    rw [←S41.invRev_pow,← t.eq,FreeGroup.invRev_append,cut.hv,List.append_assoc _ e₁]
  have bigW := (t.margins rfl cut hp hq hm).2.2.2.2.1
  obtain ⟨b,hb,fb⟩ := hm.1
  obtain ⟨N,preP,suff,_⟩ := align t.pos (t.root.inverse le_rfl) ((at_root rfl t.pos).mp hb)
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

  have prefB : H++invRev B++invRev (W++Y) <+: (List.replicate n a).flatten := by
      refine ⟨invRev d₂,?_⟩
      rw [← hB] at eq
      simpa only [FreeGroup.invRev_append,List.append_assoc] using eq
  have canV : L'++d₃++invRev (invRev (W++Y))++(D++V) ∈ T.Can k := by
      rw [FreeGroup.invRev_invRev]
      have hh := cut.hres
      change (setData T (withRoots T)).can k _ = _ at hh
      rw [setData_can_of_le T (withRoots T) le_rfl,List.append_assoc _ e₃,hq,← hD] at hh
      have hh' := T.toTower.can_mem k le_rfl (F++invRev S++R)
      rw [hh] at hh'
      simpa only [List.append_assoc] using hh'
  have eqB : oldClass T (invRev B) * oldClass T (D++V) = oldClass T R := by
      have et := (setData T (withRoots T)).toTower.triAt_cls (i:=k) cut.triE
      have j : oldClass T (invRev e₁) * oldClass T (e₃++R') = oldClass T R := by
        unfold oldClass
        rw [cut.hR,Tower.cls_invRev,Tower.cls_append,Tower.cls_append,← et]
        group
      rw [hq,← hD,List.append_assoc,← hB,FreeGroup.invRev_append] at j
      unfold oldClass at *
      rw [Tower.cls_append,Tower.cls_invRev _ _ Y,Tower.cls_append, mul_assoc,inv_mul_cancel_left] at j
      exact j
  have tight : s+21*a.length<w → a.length≠q ∧ (q<a.length → w ≤ s+22*a.length) ∧ w < H.length+B.length+21*a.length := by
    intro big
    obtain ⟨ne,sm,fail⟩ := guard big
    refine ⟨ne,sm,?_⟩
    by_contra! low
    apply fail
    refine ⟨F,H,R,invRev B,invRev (W++Y),L'++d₃,D++V,a,rfl,le_rfl,?_,?_,?_,t.root,rfl,?_,?_,?_,?_⟩
    · rwa [List.length_append]
    · rw [List.length_append,FreeGroup.invRev_length];omega
    · rw [FreeGroup.invRev_length,List.length_append];omega
    · exact prefB
    · exact canV
    · exact eqB
    · rw [FreeGroup.invRev_invRev]
      refine ⟨[],⟨_,List.nil_append _⟩,rfl,?_⟩
      rw [List.append_nil]
      apply Sec72.fracPower_infix fr
      exact ⟨P,D,by simp only [List.append_assoc,hD]⟩

  have tighten : s+21*a.length<w → a.length<q → 76*a.length < (P++W++Q).length → 0<B.length →
      (126*a.length < w ∧ H.length ≤ (P++W++Q).length+12*a.length ∧ n*a.length<w+65*a.length ∨
       H.length ≤ (P++W++Q).length ∨
       P.length+11*a.length ≤ d₂.length+e ∧ H.length ≤ (P++W++Q).length+12*a.length) → False := by
    intro gt less lower exist zone
    obtain ⟨C,W',b',E',sub',large,limit,stop,rb',lt,fr',recover,bc⟩ := cover gt less t rfl rfl rfl (by omega)
    have sub := (List.prefix_append _ E').trans sub'
    have bsize : (invRev B).length < 10*a.length := by rw [FreeGroup.invRev_length]; omega
    have ulen : (invRev B).length = B.length := FreeGroup.invRev_length
    have d0 : D.length = 0 := by omega
    rw [List.length_append,List.length_append] at lower
    simp only [List.length_append] at zone
    have far : H.length+(invRev B).length+6*a.length < C.length+W'.length := by
      rcases zone with h|h|h <;> omega
    have notNext : ∀ Z, Z <+: invRev (invRev B) → Z <+: D++V → 0<Z.length → False := by
      intro Z f g l
      rw [FreeGroup.invRev_invRev] at f
      have d0 : D=[] := List.length_eq_zero_iff.mp (by omega)
      rw [d0,List.nil_append] at g
      have yq : Y=Q := by rwa [d0,List.append_nil] at hD
      obtain ⟨J,hJ⟩ := g
      obtain ⟨E,hE⟩ := f
      obtain ⟨C₀,hC⟩ := preP
      have fr : FracPower (invRev a) (P++W++Q++Z) := by
        refine ⟨N+n,C₀,E++invRev H,?_⟩
        rw [flatten_replicate_add,←base,←hB,yq,←hE,List.append_assoc d₂ W,←List.append_assoc
          (List.replicate N (invRev a)).flatten d₂,←hC]
        simp only [List.append_assoc]
      have vanish := (hm.2 [] Z X J (by simp) hJ.symm
        ⟨invRev a,(at_root (D:=withRoots T) rfl t.pos).mpr (t.root.inverse le_rfl),
          by simpa only [List.nil_append] using fr⟩).2
      rw [vanish,List.length_nil] at l
      omega
    obtain ⟨U,eu,lo,up,_,re⟩ := recover.locate t.pos t.root rb' lt sub fr' far (by omega)
      bsize prefB (by rw [FreeGroup.invRev_length,List.length_append];omega) canV eqB (by omega) notNext
    have su := congrArg List.length eu
    simp only [List.length_append] at su
    have found : H++invRev B++U++E' <+: (List.replicate n a).flatten := by rwa [eu]
    apply nearPay t found (by omega) (by omega) rb' lt re lo up bsize
    let δ := (n-191)/2
    have splitN : n = 191 + 2*δ := by unfold δ; omega
    have lenN : n*a.length = 191*a.length + 2*(δ*a.length) := by
      calc
        n*a.length = (191+2*δ)*a.length := congrArg (fun z => z*a.length) splitN
        _ = _ := by rw [Nat.add_mul,Nat.mul_assoc]
    have extra (α : ℕ) (price : H.length + 2*(δ*a.length) ≤ P.length+W.length+Q.length+2*(α*a.length)) :
        LeftExcess T F R a S H (invRev B) α := by
      refine ⟨X,V,L',d₁,d₂,d₃,W,e₁,e₂,e₃,R',P,Q,cut,hp,hq,hm,?_⟩
      rw [Nat.mul_assoc 2 α]
      omega
    have moved : (6+δ)*a.length=6*a.length+δ*a.length := Nat.add_mul ..
    rcases zone with high|expands|bad
    · exact .inl ⟨6+δ,by omega,.inr (extra (6+δ) (by omega))⟩
    · by_cases atBase : δ=0
      · have z : δ*a.length = 0 := by rw [atBase, Nat.zero_mul]
        by_cases early : E'.length<9*a.length
        · exact .inl ⟨0,by omega,.inr (extra 0 (by omega))⟩
        exact .inr ⟨by omega,.inr (.inr (extra 0 (by omega)))⟩
      have step : a.length ≤ δ*a.length := by
        simpa using Nat.mul_le_mul_right a.length (show 1 ≤ δ by omega)
      exact .inl ⟨δ,by omega,.inr (extra δ (by omega))⟩
    by_cases higher : 193 ≤ n
    · have lower193 := Nat.mul_le_mul_right a.length higher
      have guardLength := (tight gt).2.2
      exact .inl ⟨2,by omega,.inl (by omega)⟩
    by_cases early : E'.length<9*a.length
    · exact .inl ⟨1,by omega,.inl (by omega)⟩
    by_cases big : 10*a.length < U.length
    · exact .inr ⟨by omega,.inr (.inl big)⟩
    exact .inr ⟨by omega,.inl (by omega)⟩
  obtain ⟨bound,high,credit⟩ := credit_bounds (h:=H.length) (p:=a.length)
    (g:=(P++W++Q).length) (d:=d₂.length) (P:=P.length) (Q:=Q.length)
    (u:=e₁.length) (B:=B.length) (D:=D.length) pos ample
    (by simp only [List.length_append];omega) (by omega) dich sd ox oy tighten
    (by omega) cap ex approx.1 tight
  refine ⟨bound,approx.2.resolve_left high.not_ge,?_⟩
  apply credit_of_first t rfl corr
  have first := first_size t rfl cut hp hq hm
  omega

end Burnside253.Paths.WindowTurn
end

-- Burnside253/FastArmCore
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! If the new reading exceeds its old prefix by more than 21 periods, it
passes right through D and W. In this case the inverse reading would force
two distinct periods on a common very long factor. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G : Wd m} {I : Span}


private theorem guard_reject (tr : Bridge213 T q Z R D W)
    (e : A = L++Z++R)
    (guard : OneGuard (nextRoots T hn) (L++D) W q)
    (word : ∃ a ∈ (nextRoots T hn).set, a.length=q ∧ FracPower a W)
    {x : Line (Fin m × Bool)} (cx : (nextRoots T hn).family.current x)
    {w : ℕ} (read : Reads (L++D++W++E) x i (i+w))
    (more : L.length-i+21*x.p<w) (low : i + 52*x.p ≤ L.length) (d : D.length ≤ 10*x.p)
    (v : W.length ≤ 11*x.p) (v' : x.p < W.length)
    (a : i+w ≤ L.length+D.length+W.length+10*x.p)
    (reach : (L++D++W).length ≤ i+w) :
    x.p≠q ∧ (q<x.p → w ≤ L.length-i+22*x.p) ∧ ¬RecoveredZero T A L i x.p (2*(w-(L.length-i)-21*x.p)) := by
  have pos := x.pos
  have high := reach
  simp only [List.length_append] at high
  have pe : x.p ≠ q := by
    intro bad
    let J := L.take i
    let U := (L++D++W++E).take w
    have jl : J.length=i := by unfold J;rw [List.length_take];omega
    have ul : U.length=w := by
      have := read.bound
      unfold U
      rw [List.length_take]
      omega
    have full : J <+: L++D++W++E :=
      (List.take_prefix i L).trans ⟨D++W++E,by simp only [List.append_assoc]⟩
    obtain ⟨b,hb,z,rfl⟩ := cx
    apply OneGuard.reject229 guard hb (show b.length=q from bad) (J:=J) (U:=U) (E:=E) _ full
      (by omega) _ _ word
    all_goals try rw [jl,ul]; exact read
    all_goals rw [List.length_append];omega
  have narrow : q<x.p → w ≤ L.length-i+22*x.p := by
    intro bad
    obtain ⟨b',hb',per',frac⟩ := word
    obtain ⟨r,rd⟩ := (frac_iff hb'.prim (L++D) W E).mp frac
    let y := lineOf b' hb'.prim r
    have cy : (nextRoots T hn).family.current y := ⟨_,hb',r,rfl⟩
    have py : y.p = q := per'
    have ne : x ≠ y := by intro eq;rw [eq] at pe;omega
    have common : Match x y (L++D).length W.length := by
      rw [← Nat.add_sub_cancel_left (L++D).length W.length]
      exact read.common rd (by rw [List.length_append];omega) le_rfl
        (by rw [List.length_append] at reach;exact reach) le_rfl
    have sh := (Geometry.overlap cx cy ne common).2.1
    omega
  refine ⟨pe,narrow,?_⟩
  intro res
  let P := L.take i
  let X := L.drop i
  have pl : P.length = i := by unfold P;rw [List.length_take]; omega
  have l : L = P++X := (List.take_append_drop i L).symm
  have xl : X.length = L.length-i := List.length_drop
  obtain ⟨b,hb,z,rfl⟩ := cx
  have pow : FracPower b (X++D++W) := by
    refine (frac_iff hb.prim P _ E).mpr ⟨z,?_⟩
    rw [← List.append_assoc P,← List.append_assoc P,← l,← List.length_append,
      ← List.append_assoc P,← List.append_assoc P,← l,pl]
    exact read.restrict le_rfl (by simp only [List.length_append];omega) reach
  exact res.reject_distinct tr e hn hb rfl pe (by omega) l pl pow (by omega) (.inl (by omega)) (by omega)

private theorem telescope_credit {i j a b c d D E : ℕ} (bound : i+j ≤ a+b+c+d)
    (mid : 2*(min (i+j) (a+b)-max i a) ≤ D)
    (last : 2*(min (i+j) (a+b+c+d)-max i (a+b+c)) ≤ E) :
    2*j ≤ 2*(min (i+j) a-i) + D + 2*(min (i+j) (a+b+c)-max i (a+b)) + E := by
  have step (x y : ℕ) (h : x ≤ y) :
      2*(min (i+j) y-i) ≤ 2*(min (i+j) x-i)+2*(min (i+j) y-max i x) := by omega
  have a₁ := (step a (a+b) (by omega)).trans (Nat.add_le_add_left mid _)
  have a₂ := step (a+b) (a+b+c) (by omega)
  have a₃ := (step (a+b+c) (a+b+c+d) (by omega)).trans (Nat.add_le_add_left last _)
  rw [min_eq_left bound,Nat.add_sub_cancel_left] at a₃
  exact a₃.trans (Nat.add_le_add_right (a₂.trans (Nat.add_le_add_right a₁ _)) _)


set_option maxHeartbeats 800000 in
theorem guard_fit [Burnside253.Paths.Hub.Stable T] (mix : Mix T) (lb : 191 ≤ n) (hx : A ∈ Decided.fixedWords T)
    (e : A = L++Z++R)
    (d : Fits (nextRoots T hn).set 20 D) (v : Fits (nextRoots T hn).set 22 W)
    (f : Fits (nextRoots T hn).set 20 E)
    (tr : Bridge213 T q Z R D W)
    (guard : OneGuard (nextRoots T hn) (L++D) W q)
    (word : ∃ a ∈ (nextRoots T hn).set, a.length=q ∧ FracPower a W)
    {x : Line (Fin m × Bool)} (cx : (nextRoots T hn).family.current x)
    {w : ℕ} (read : Reads (L++D++W++E) x i (i+w))
    (big : n*x.p<w+72*x.p) :
    i+52*x.p ≤ L.length ∧ L.length ≤ i+w ∧ w ≤ L.length-i+31*x.p ∧
    (L.length-i+21*x.p<w → x.p≠q ∧ (q<x.p → w ≤ L.length-i+22*x.p) ∧ ¬RecoveredZero T A L i x.p (2*(w-(L.length-i)-21*x.p))) := by
  have l := (TailChart.fixed_strip38 mix (by omega) hx).2.infix
    (show L <:+: A by rw [e];exact ⟨[],Z++R,by simp [List.append_assoc]⟩)
  rw [← nextRoots_eq T (withRoots T) hn rfl] at l
  have bound := read.bound
  have mid := inside d cx (P:=L) (Q:=W++E)
    (by rw [← List.append_assoc (L++D)];exact read)
  have last := inside f cx (P:=L++D++W) (Q:=[]) (by rw [List.append_nil];exact read)
  have core := inside v cx read
  have early := inside l cx (P:=[]) (Q:=D++W++E)
    (by simp only [List.nil_append,List.append_assoc] at read ⊢;exact read)
  simp only [List.length_append,List.length_nil,Nat.zero_add,Nat.add_mul] at mid last core early bound
  have total := telescope_credit bound mid last

  rw [Nat.max_zero] at early
  have pos := x.pos
  have num := Nat.mul_le_mul_right x.p lb
  have past : i+52*x.p ≤ L.length := by omega
  have reach : L.length ≤ i+w := by omega
  have cap : w ≤ L.length-i+31*x.p := by omega
  refine ⟨past,reach,cap,?_⟩
  intro more
  have next' : L.length+D.length+W.length < i+w := by
    by_contra! no
    have z := telescope_credit (d:=0) (D:=20*x.p) (E:=0) no mid (by omega)
    omega
  rw [min_eq_right next'.le,max_eq_right (by omega),Nat.add_sub_cancel_left] at total core
  rw [min_eq_right (by omega),max_eq_right (by omega),Nat.add_sub_cancel_left] at mid
  rw [min_eq_left bound,max_eq_right (by omega)] at last
  exact guard_reject tr e guard word cx read more past (by omega) (by omega) (by omega) (by omega)
    (by simp only [List.length_append]; omega)
end Burnside253.Paths.WindowTurn

/-! Quantitative left arm estimate. Every extension of the arm enjoys the
bound, including an arbitrary continuation on the right. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E U V : Wd m} {I J : Span}

/-- A long reading is allowed if its eventual inverse reading is
correspondingly longer, independently of the right extension. -/
def CreditFit (T : TowerFull m n 10 0 (k : ℕ∞)) (U : Wd m) : Prop :=
  ∀ {hn : 1 ≤ n} {X : Wd m} {p : ℕ} {J : Span}, U <+: X → Bar (nextRoots T hn) X p J →
    let w := min J.stop U.length - J.start
    w+72*p ≤ n*p ∨ (Margin n p w ∧
      PriorSmall (nextRoots T hn) X p J.start ∧
      FirstCredit T (withRoots T) X p J.start (w+72*p-n*p+2))

theorem CreditFit.trim (h : CreditFit T U) (lb : 83 ≤ n) (sub : V <+: U) : CreditFit T V := by
  intro hn X p J pre bar
  let v := min J.stop V.length - J.start
  by_cases ordinary : v+72*p ≤ n*p
  · exact .inl ordinary
  right
  have same : SamePrefix X U V.length := by
    obtain ⟨Y,rfl⟩ := pre
    obtain ⟨M,rfl⟩ := sub
    intro t ht
    rw [List.getElem?_append_left ht,List.getElem?_append_left ht]
  obtain ⟨len,x,cx,rfl,rx⟩ := bar
  have num := Nat.mul_le_mul_right x.p lb
  have long : J.start+11*x.p ≤ V.length := by unfold v at ordinary;omega
  have read : Reads U x J.start (J.start+v) :=
    (rx.toReads.restrict le_rfl (by omega) (by unfold v;omega)).copy same
      (by unfold v;omega) sub.length_le
  obtain ⟨stop,le,old⟩ := extend_right read (by
    intro t ht
    rw [←same t (by have := x.pos;omega)]
    exact rx.left t ht)
  let K : Span := ⟨J.start,stop-J.start⟩
  have oldBar : Bar (nextRoots T hn) U x.p K := by
    refine Bar.of_long (by change 11*x.p ≤ stop-J.start;omega) cx rfl ?_
    change Run U x J.start (J.start+(stop-J.start))
    rwa [Nat.add_sub_of_le (by omega)]
  have bound : v ≤ min K.stop U.length - K.start := by
    have := old.bound
    change _ ≤ min (J.start+(stop-J.start)) U.length-J.start
    omega
  rcases h (List.prefix_refl _) oldBar with fit|⟨fit,small,cost⟩
  · omega
  have newBar : Bar (nextRoots T hn) X x.p J := ⟨len,x,cx,rfl,rx⟩
  refine ⟨?_,small.transfer oldBar newBar rfl long sub pre,?_⟩
  · intro k hk
    have := fit k hk
    exact le_trans (Nat.add_le_add_right bound _) this
  apply FirstCredit.change (cost.mono (by omega))
  obtain ⟨Y,hY⟩ := pre
  obtain ⟨M,hM⟩ := sub
  change X.take (J.start+11*x.p) = U.take (J.start+11*x.p)
  rw [←hY,←hM,List.take_append_of_le_length long,List.take_append_of_le_length long]

theorem CreditFit.of_fits (lb : 144 ≤ n)
    (fit : Fits (nextRoots T hn).set (n+(n-144)) U) : CreditFit T U := by
  intro h X p J pre bar
  left
  obtain ⟨_,x,cx,rfl,run⟩ := bar
  by_cases short : U.length < J.start
  · have := Nat.mul_le_mul_right x.p lb;omega
  obtain ⟨R,rfl⟩ := pre
  have bound := inside fit cx (P:=[]) (Q:=R) (by rw [List.nil_append];exact run.toReads)
  simp only [List.length_nil,Nat.zero_add,Nat.max_zero,Nat.add_mul,Nat.sub_mul] at bound
  have := Nat.mul_le_mul_right x.p lb
  omega

theorem old_charge [Splice6 T] [Burnside253.Paths.Hub.Stable T] (mix : Mix T) (lb : 191 ≤ n) (hx : A ∈ Decided.fixedWords T)
    (e : A = L++Z++R) (fit : Fits (nextRoots T hn).set 20 Z)
    (bar : Bar (nextRoots T hn) A q I) (wide : 24*q ≤ I.width)
    (st : I.start = L.length + Z.length)
    (echo : Echo T A L (L.length+Z.length))
    (nearPay : NearPay T) {w : ℕ} (cover : L.length-J.start+21*p<w → p<q → ReadAt T A p J.start (L.length-J.start) w) (old : Bar (nextRoots T hn) A p J)
    (lo : J.start+52*p ≤ L.length) (hi : L.length ≤ J.stop)
    (cap : w ≤ L.length-J.start+31*p) (big : n*p<w+72*p)
    (guard : L.length-J.start+21*p<w → p≠q ∧ (q<p → w ≤ L.length-J.start+22*p) ∧
      ¬RecoveredZero T A L J.start p (2*(w-(L.length-J.start)-21*p))) :
    Margin n p w ∧ PriorSmall (nextRoots T hn) A p J.start ∧
      FirstCredit T (withRoots T) A p J.start (w+72*p-n*p+2) := by
  have pos := old.pos
  have bound : 2*J.width ≤ (n+28)*p := by
    have f := (TailChart.fixed_strip38 mix (by omega) hx).2
    rw [← nextRoots_eq T (withRoots T) hn rfl] at f
    obtain ⟨_,x,cx,rfl,rx⟩ := old
    simpa only [Span.stop,Nat.add_sub_cancel_left] using Marks.reading_fit f cx rx.toReads
  obtain ⟨C,c⟩ := ChartOf.of_fixed hx
  have fixed := c.membership.mp hx
  obtain @⟨N,r,O,one,_,g,ix,h,_⟩ := c
  obtain ⟨j,hj,eqJ,hp⟩ := Pin.locate ix g.pin_start old (by unfold Span.stop at hi;omega)
  have cost := h.cutPrice mix (by omega) ix fixed e fit bar (by omega) st hj (by rw [←eqJ];omega)
    (by rw [←eqJ];exact hi)
    (by rw [←eqJ,←hp];have := Nat.mul_le_mul_right p lb;omega)
    (fun h eq => echo (by have z := (g.next (x:=zero) h rfl).side;rw [g.start] at z;exact z)
      (eq.symm.trans st))
  have side := (g.next hj (x:=zero) rfl).side
  rw [g.start] at side
  rw [←hp,←eqJ] at side cost
  exact credit_side mix lb (Burnside253.Paths.Hub.Stable.ho (T:=T)) side hi bound (by omega) cap (by omega) (by omega) cost nearPay cover guard

end Burnside253.Paths.WindowTurn
end

-- Burnside253/FastArm
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E U V : Wd m} {I J : Span}

set_option maxHeartbeats 800000 in
theorem left_credit [Splice6 T] (nearPay : NearPay T) [Burnside253.Paths.Hub.Stable T] (mix : Mix T) {d₁ d₂ : ℕ} (lb : 191 ≤ n) (hx : A ∈ Decided.fixedWords T)
    (e : A = L++Z++R) (fit : Fits (nextRoots T hn).set 20 Z)
    (bar : Bar (nextRoots T hn) A q I) (wide : 24*q ≤ I.width)
    (st : I.start = L.length + Z.length)
    (d : Fits (nextRoots T hn).set d₁ D) (w : Fits (nextRoots T hn).set 22 W)
    (f : Fits (nextRoots T hn).set d₂ E)
    (sum : d₁+d₂ = 40)
    (special : d₁=20 ∧ BridgeWithPrefix T q L Z R D W E)
    (echo : Echo T A L (L.length+Z.length))
    (guard : OneGuard (nextRoots T hn) (L++D) W q)
    (word : ∃ a ∈ (nextRoots T hn).set, a.length = q ∧ FracPower a W) :
    CreditFit T (L++D++W++E) := by
  obtain ⟨rfl,tr⟩ := special
  have : d₂=20 := by omega
  subst d₂
  intro one X p J pre current
  let V := L++D++W++E
  let v := min J.stop V.length - J.start
  change v+72*p ≤ n*p ∨ _
  by_cases ordinary : v+72*p≤n*p
  · exact .inl ordinary
  right
  have pos := current.pos
  have num := Nat.mul_le_mul_right p lb
  have a : L <+: A := ⟨Z++R,by rw [e,List.append_assoc]⟩
  have b : L <+: X := (show L <+: V from ⟨D++W++E,by simp [V,List.append_assoc]⟩).trans pre
  have same : SamePrefix X A L.length := by
    obtain ⟨Y,rfl⟩ := b
    obtain ⟨M,rfl⟩ := a
    intro t ht
    rw [List.getElem?_append_left ht,List.getElem?_append_left ht]
  have sameV : SamePrefix X V V.length := by
    obtain ⟨Y,h⟩ := pre
    change V++Y=X at h
    intro t ht
    rw [←h,List.getElem?_append_left ht]
  obtain ⟨len,x,cx,rfl,rx⟩ := current
  have read : Reads V x J.start (J.start+v) :=
    (rx.toReads.restrict le_rfl (by omega) (by unfold v;omega)).copy sameV
      (by unfold v;omega) le_rfl
  obtain ⟨past,reach,cap,deep⟩ := guard_fit mix lb hx e d w f tr.simple guard word cx read (by omega)
  have rd := (rx.toReads.restrict (a:=J.start) (b:=L.length) le_rfl (by omega)
    (by unfold v at reach;omega)).copy same le_rfl a.length_le
  obtain ⟨stop,le,old⟩ := extend_right rd (by
    intro t ht
    rw [← same t (by omega)]
    exact rx.left t ht)
  let K : Span := ⟨J.start,stop-J.start⟩
  have oldBar : Bar (nextRoots T hn) A x.p K := by
    refine Bar.of_long (by change 11*x.p ≤ stop-J.start;omega) cx rfl ?_
    change Run A x J.start (J.start+(stop-J.start))
    rwa [Nat.add_sub_of_le (by omega)]
  have cover : L.length-J.start+21*x.p<v → x.p<q → ReadAt T A x.p J.start (L.length-J.start) v := by
    intro gt lt F H R' a₀ S t whole atF pa covered
    have lim := read.bound
    have mid := inside d cx (P:=L) (Q:=W++E) (by rw [← List.append_assoc (L++D)];exact read)
    have endp := inside f cx (P:=L++D++W) (Q:=[]) (by rw [List.append_nil];exact read)
    have core := inside w cx read
    unfold V at lim
    simp only [List.length_append] at mid endp core lim
    have posX := x.pos
    have pass : L.length+D.length+W.length < J.start+v := by omega
    have ld : D.length ≤ 10*x.p := by omega
    have vw : 109*x.p < L.length-J.start+D.length+W.length := by omega
    let U := L.drop J.start
    let P := L.take J.start
    have split : P++U = L := List.take_append_drop .. 
    have ul : U.length = L.length-J.start := List.length_drop
    have pl : P.length = J.start := by unfold P;rw [List.length_take];omega
    have eqP : F=P := by
      have v₁ : F <+: A := ⟨H++R',by rw [←List.append_assoc,whole]⟩
      have v₂ : P <+: A := (show P <+: L from ⟨U,split⟩).trans a
      rw [List.prefix_iff_eq_take.mp v₁,List.prefix_iff_eq_take.mp v₂,atF,pl]
    have hH : L.length ≤ (F++H).length := by
      rw [List.length_append,atF]
      exact (by omega)
    obtain ⟨tail,hh⟩ := List.prefix_of_prefix_length_le a (show F++H <+: A from ⟨_,whole⟩) hH
    have hsplit : H=U++tail := by
      rw [eqP,←split,List.append_assoc] at hh
      exact (List.append_cancel_left hh).symm
    obtain ⟨b,hb,z,rfl⟩ := cx
    have pa₁ : a₀.length = b.length := pa
    let tailLength := J.start+v-(L.length+D.length+W.length)
    let M := E.take tailLength
    let N := E.drop tailLength
    have cut : M++N=E := List.take_append_drop ..
    have sm : M.length ≤ 10*b.length := by
      unfold M tailLength
      rw [List.length_take]
      omega
    have sizeM : L.length+D.length+W.length+M.length = J.start+v := by
      unfold M tailLength
      rw [List.length_take]
      omega
    have frx : FracPower b (U++D++W++M) := by
      refine (frac_iff hb.prim P _ N).mpr ⟨z,?_⟩
      rw [←List.length_append]
      have u : P++(U++D++W++M) = L++D++W++M := by
        rw [←split];simp only [List.append_assoc]
      rw [u,List.append_assoc (L++D++W),cut,pl]
      simp only [List.length_append,sizeM]
      exact read
    have base : []++U++(tail++S)=(List.replicate n a₀).flatten := by
      rw [List.nil_append,←List.append_assoc,←hsplit,t.eq]
    obtain ⟨N',_,sub,_⟩ := align_for_deep one t.root hb base (by omega) pa
      (show FracPower b ([]++U++(D++W++M)) by simpa only [List.nil_append,List.append_assoc] using frx)
    have pre := List.prefix_of_prefix_length_le sub (List.prefix_append (tail++S) _)
      (by have sz := congrArg List.length base
          simp only [List.nil_append,List.length_append,length_flatten_replicate] at sz ⊢
          rw [pa] at sz
          have strip := (TailChart.fixed_strip38 mix (by omega) hx).2
          rw [← nextRoots_eq T (withRoots T) hn rfl] at strip
          have room := strip a₀ t.root H (by rw [←whole];exact ⟨F,R',rfl⟩)
            ⟨n,by rw [←t.eq];exact List.infix_append_left⟩
          rw [Nat.add_mul,pa] at room
          change D.length ≤ 10*b.length at ld
          change 0<b.length at posX
          have ww : W.length ≤ 11*b.length := by omega
          omega)
    obtain ⟨bb,C,V',et,hbb,per,fr,recov⟩ := tr.recover
      (by rw [← e,←whole];exact t.can) cut (by omega)
    have sc := congrArg List.length et
    rw [List.length_append] at sc
    refine ⟨U++D,W++C,bb,V',?_,?_,?_,?_,hbb,by omega,fr,?_,?_⟩
    · obtain ⟨Z,hz⟩ := pre
      rw [←base,List.nil_append,←hz,←et]
      exact ⟨Z,by simp only [List.append_assoc]⟩
    · simp only [List.length_append];omega
    · simp only [List.length_append];omega
    · omega
    · rw [whole,e,←List.append_assoc F,eqP,split]
      exact recov
    · rw [List.length_append];omega
  obtain ⟨upper,small,cost⟩ := old_charge (J:=K) mix lb hx e fit bar wide st echo nearPay cover oldBar
    past (by change L.length ≤ J.start+(stop-J.start);omega) cap (by omega) deep
  have newBar : Bar (nextRoots T hn) X x.p J := ⟨len,x,cx,rfl,rx⟩
  refine ⟨upper,small.transfer oldBar newBar rfl (by omega) a b,?_⟩
  apply FirstCredit.change cost
  obtain ⟨Y,hY⟩ := b
  obtain ⟨M,hM⟩ := a
  change X.take (J.start+11*x.p) = A.take (J.start+11*x.p)
  rw [←hY,←hM,List.take_append_of_le_length (by omega),List.take_append_of_le_length (by omega)]

end Burnside253.Paths.WindowTurn

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
theorem credit_of_fits {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {U : Wd m}
    (lb : 144 ≤ n) (fit : Fits (roots (withRoots T) n) (n+(n-144)) U) : CreditFit T U := by
  rw [← nextRoots_eq T (withRoots T) (by omega) rfl] at fit
  exact CreditFit.of_fits lb fit
end Burnside253.Paths.WindowTurn
end
