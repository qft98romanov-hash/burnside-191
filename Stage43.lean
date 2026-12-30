module
public import Stage27
public import Stage31
public import Stage32
public import Stage33
public import Stage41
public import Stage42

@[expose] public section

-- Burnside253/StrongPrice
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}

theorem NarrowFork.tight (nf : NarrowFork T) (mix : Mix T) (hn : n=191) :
  ∀ {F H R a S X Y U b B L' d₁ d₂ d₃ e₁ e₂ e₃ R' P V Q : Wd m},
    Ready T (withRoots T) F H R a S →
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 F R (invRev S) L' d₁ d₂ d₃ V e₁ e₂ e₃ R' →
    L'++d₃=X++P → e₃++R'=Q++Y →
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc X (P++V++Q) Y →
    H++B++U <+: (List.replicate n a).flatten →
    113*a.length < H.length+B.length+U.length →
    Selection.Root T k b → a.length < b.length → FracPower b U →
    RecoverArm T (F++H++R) (F++(H++B)) U b → H.length ≤ 95*a.length →
    8*a.length < U.length → U.length < 11*a.length → B.length < 10*a.length →
    e₁=Q++invRev B →
    H.length ≤ (P++V++Q).length → (10*a.length < U.length ∨ d₂.length+a.length < P.length) →
    b.length ≤ U.length →
    P.length < d₂.length+a.length ∧ 10*a.length < U.length ∧
    92*a.length < H.length ∧ H.length < 94*a.length ∧ 8*a.length < B.length ∧
    9*a.length < b.length ∧ b.length < 10*a.length ∧ U.length < a.length+b.length ∧
    H.length < 83*a.length+U.length ∧ 30*a.length < B.length+2*U.length := by
  intro F H R a S X Y U b B L' d₁ d₂ d₃ e₁ e₂ e₃ R' P V Q
    r cut hp hq hm sub large hb lt fr recov sh wide cap ss be hg alt qU
  have one : OneCap T a := nf r sub (by rw [List.length_append];omega) hb lt fr recov sh wide qU
  have strict := one.margins mix (by omega) r cut hp hq hm
  have long : 10*a.length < U.length := by omega
  have ha := r.root
  have fw : FracPower a U := ⟨n,List.infix_append_right.trans sub.isInfix⟩
  obtain ⟨i,x⟩ := (frac_iff ha.prim [] U []).mp fw
  obtain ⟨j,y⟩ := (frac_iff hb.prim [] U []).mp fr
  have cx : (nextRoots T r.pos).family.current (lineOf a ha.prim i) := ⟨_,ha,i,rfl⟩
  have cy : (nextRoots T r.pos).family.current (lineOf b hb.prim j) := ⟨_,hb,j,rfl⟩
  have diff : lineOf a ha.prim i ≠ lineOf b hb.prim j := fun e =>
    lt.ne (congrArg Line.p e)
  have mt := x.common y le_rfl le_rfl le_rfl le_rfl
  rw [Nat.add_sub_cancel_left,List.length_nil] at mt
  have z : U.length < a.length + b.length := (overlap cx cy diff mt).2.1
  have top : b.length < 10*a.length := by
    by_contra! bad
    exact (nextRoots T r.pos).family.exclude cx cy bad 0 0
      (fun i hi => mt _ (by omega) (by change i < 10*a.length at hi;omega))
  have len := congrArg List.length r.eq
  have size := congrArg List.length cut.hv
  simp only [be,List.length_append,FreeGroup.invRev_length,length_flatten_replicate] at size len hg
  rw [hn] at len
  omega
#print axioms NarrowFork.tight
end Burnside253.Paths.WindowTurn
end

-- Burnside253/LineRank
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

open Decided (fixedWords)

def PreviousProduct (T : TowerFull m n 10 0 (k : ℕ∞)) (lb : 191≤n) : Prop :=
  ∀ X Z : Wd m, X ∈ fixedWords T → Z ∈ fixedWords T →
    ∃ L E R U M V, L <+: X ∧ R <:+ Z ∧
      Prepared T (by omega) L E R U M V (Decided.rule227 lb T (X++Z)) ∧
      SplitCenter (nextRoots T (by omega)) M

variable {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)}

theorem no_opposed [Stable T] (mix : Mix T) (lb : 191 ≤ n) (odd : n%2=1)
    (sel : Selection.UpTo T k) (pos : 0<k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    (oldProduct : PreviousProduct T lb)
    (r : Ready T' (withRoots T') F H R a S)
    (sub : H++B++W <+: (List.replicate n a).flatten)
    (large : 113*a.length < H.length+B.length+W.length)
    (hb : Selection.Root T' (k+1) b) (lt : a.length < b.length)
    (recov : RecoverArm T' (F++H++R) (F++(H++B)) W b)
    (late : 92*a.length ≤ H.length) (early : H.length ≤ 94*a.length)
    (wide : 0<W.length) (opp : Opposed T a) : False := by
  obtain ⟨K,J,Y,d,q,line,enough,eq⟩ := recov
  let D := F++(H++B)++W++invRev K
  let Z := invRev (K++invRev W++(J++Y))
  let X := F++H++R
  have x : X ∈ fixedWords T := by rw [←can];exact r.can
  have z : Z ∈ fixedWords T := by
    rw [can] at q
    exact fixed_rev146 (by omega) q
  have val : Decided.rule227 lb T (X++Z) = D := by
    rw [←near_rule lb odd sel pos can rels]
    exact recover_old d eq
  obtain ⟨L,E,R',U,M,V,pre,suf,prep,structured⟩ := oldProduct X Z x z
  rw [val] at prep
  have ml : ¬ReachesLeft D L (F++H) := by
    rintro ⟨P,h,u,e⟩
    exact missed_left r sub wide (show D=F++(H++B)++W++invRev K from rfl) ⟨P,h,u.trans pre,e⟩
  obtain ⟨G,room,no⟩ := missed_right (D:=D) (Z:=Z) (F:=F) (K:=K) (U:=Y) r.pos r.root hb lt
    sub (by omega) line enough rfl rfl
  have mr : ¬ReachesRight D R' G := by
    rintro ⟨P,h,u,e⟩
    exact no ⟨P,h,u.trans suf,e⟩
  have px : (List.replicate 112 a).flatten <+: H++B++W :=
    List.prefix_of_prefix_length_le (TowerFull.pow_prefix_le (by omega : 112≤n)) sub
      (by rw [length_flatten_replicate,List.length_append,List.length_append];omega)
  obtain ⟨A,hA⟩ := px
  have w : D=F++(List.replicate 112 a).flatten++(A++invRev K) := by
    rw [← List.append_assoc,List.append_assoc F,hA]
    simp only [D,List.append_assoc]
  have ha : NewFree T a := ⟨r.root.prim,r.root.red,fun j hj => by
    rw [←rels j hj];exact r.root.fresh j hj⟩
  exact opposed_impossible mix prep lb x z pre suf ml mr structured opp ha w
    (by rw [List.length_append];omega) (by rw [List.length_append];omega) room

#print axioms no_opposed
end Burnside253.Paths.WindowTurn
end

-- Burnside253/QuietDefs
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} 
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

def QuietCenter (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (M : Wd m) : Prop :=
  ∃ A G B, M=A++G++B ∧ Sec72.Free (nextRoots T one).set 10 A ∧ Sec72.Free (nextRoots T one).set 10 B ∧
    (Sec72.Free (nextRoots T one).set 10 G ∨ ∃ a, a ∈ (nextRoots T one).set ∧ FracPower a G)
def QuietPrevious (T : TowerFull m n 10 0 (k : ℕ∞)) (lb : 191≤n) : Prop :=
  ∀ X Z : Wd m, X ∈ Decided.fixedWords T → Z ∈ Decided.fixedWords T →
    ∃ L E R U M V, L <+: X ∧ R <:+ Z ∧
      Prepared T (by omega) L E R U M V (Decided.rule227 lb T (X++Z)) ∧
      QuietCenter T (by omega) M
end Burnside253.Paths.WindowTurn
end

-- Burnside253/QuietClear
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} 
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

def QuietClear (T : TowerFull m n 10 0 (k : ℕ∞)) (lb : 191≤n) : Prop :=
  ∀ X Z : Wd m, X ∈ Decided.fixedWords T → Z ∈ Decided.fixedWords T →
    ∃ L E R U M V, L <+: X ∧ R <:+ Z ∧
      Prepared T (by omega) L E R U M V (Decided.rule227 lb T (X++Z)) ∧
      QuietCenter T (by omega) M ∧ CheapInput T (by omega) X Z (U++M++V)
end Burnside253.Paths.WindowTurn
end

-- Burnside253/ResidueRank
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.Hub
open Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action Track First BurnsideOdd.S71d Burnside253.Stage
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Decided (fixedWords)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}

theorem residue_seed (lb : 191 ≤ n) (ho : n%2=1) (eqn : n=191) :
    ∃ U : TowerFull 2 n 10 0 ((1 : ℕ) : ℕ∞), Selection.UpTo U 1 ∧ Mix U ∧ Splice6 U ∧ NearPay U := by
  have hn : 3 ≤ n := by omega
  obtain ⟨U,hs,_,_,fix,nf⟩ := First.initial (m := 2) hn ho (by decide : 5 ≤ 10) _
    (towerZeroTriv_decTriv n 10 (by decide))
  refine ⟨U,⟨fun _ => hs 1 le_rfl, fun j hj h => False.elim (by omega)⟩,?_⟩
  have mix : Mix U := by
    intro a Z L R P Q pa ca fresh _ _ x y
    rcases run_or_break (FreeGroup.IsReduced.infix ca List.infix_append_left)
      (List.length_pos_iff.mp pa.length_pos) with ⟨e,c,ec⟩|⟨c,d,sub,ne⟩
    · have h : a=(List.replicate e [c]).flatten := by rwa [List.flatten_replicate_singleton]
      have one := pa _ _ h
      rw [one,S41.pow_one] at h
      exfalso
      apply fresh 1 le_rfl
      rw [(hs 1 le_rfl).1 rfl,h]
      refine ⟨[c],rfl,?_,rfl⟩
      change FreeGroup.IsReduced (_ ++ _)
      rw [List.flatten_replicate_singleton,← List.replicate_add]
      exact isReduced_rep _ _
    unfold joinAt at x y ⊢
    have u := (nf _).mp x
    have v := (nf _).mp y
    refine U.ih9 _ le_rfl _ _ ?_ (List.infix_refl _) ?_
    swap
    · intro e
      have sz := congrArg List.length e
      simp only [List.length_append,length_flatten_replicate,List.length_nil] at sz
      have := pa.length_pos;omega
    apply (nf _).mpr
    exact NF.glue (u.infix List.infix_append_left)
      (v.infix (by rw [List.append_assoc];exact List.infix_append_right))
      (sub.trans (show a <:+: (List.replicate 2 a).flatten by
        have s:= S41.pow_prefix_pow a (by decide : 1 ≤ 2)
        rw [S41.pow_one] at s;exact s.isInfix)) ne
  refine ⟨mix,?_,NearPay.seed lb ho eqn hs mix fix nf⟩
  constructor
  intro a Z L R P Q pa ca fresh _ _ x y
  rcases run_or_break (FreeGroup.IsReduced.infix ca List.infix_append_left)
    (List.length_pos_iff.mp pa.length_pos) with ⟨e,c,ec⟩|⟨c,d,sub,ne⟩
  · have h : a=(List.replicate e [c]).flatten := by rwa [List.flatten_replicate_singleton]
    have one := pa _ _ h
    rw [one,S41.pow_one] at h
    exfalso
    apply fresh 1 le_rfl
    rw [(hs 1 le_rfl).1 rfl,h]
    refine ⟨[c],rfl,?_,rfl⟩
    change FreeGroup.IsReduced (_ ++ _)
    rw [List.flatten_replicate_singleton,← List.replicate_add]
    exact isReduced_rep _ _
  unfold joinAt at x y ⊢
  have u := (nf _).mp x
  have v := (nf _).mp y
  apply (nf _).mpr
  exact NF.glue (u.infix List.infix_append_left)
    (v.infix (by rw [List.append_assoc];exact List.infix_append_right))
    (sub.trans (show a <:+: (List.replicate 6 a).flatten by
      have s:= S41.pow_prefix_pow a (by decide : 1 ≤ 6)
      rw [S41.pow_one] at s;exact s.isInfix)) ne

def ReducedStep (n : ℕ) : Prop :=
  ∀ (j : ℕ) (T : TowerFull 2 n 10 0 ((j+1 : ℕ) : ℕ∞))
    (T' : TowerFull 2 n 10 0 ((j+1+1 : ℕ) : ℕ∞)),
    Selection.UpTo T (j+1) → Mix T → Splice6 T → NearPay T →
    T'.Can (j+1+1) = fixedWords T →
    (∀ i, i ≤ j+1+1 → T'.Rel i = (setData T (withRoots T)).Rel i) →
    Remainder T T'

theorem via_residue (lb : 191 ≤ n) (ho : n%2=1) (hn : n=191) (res : ReducedStep n)
    (prod : ∀ (j : ℕ) (T : TowerFull 2 n 10 0 ((j+1 : ℕ) : ℕ∞)),
      Selection.UpTo T (j+1) → Mix T → Splice6 T → NearPay T → IH10At lb T) :
    Infinite (Burnside 2 n) := by
  obtain ⟨U,h,hu⟩ := residue_seed (by omega) ho hn
  have par : Step.Parameters n ((n+83)/2) ((n-83)/2) := by constructor <;> omega
  refine infinite_of_next par (fun _ T => Mix T ∧ Splice6 T ∧ NearPay T) ⟨U,h,hu⟩ ?_
  intro j u
  have hs := u.2.1
  obtain ⟨hmix,six,fork⟩ := u.2.2
  letI : Stable u.1 := ⟨hmix,lb,ho,hs,by omega⟩
  letI : Splice6 u.1 := six
  have local_ok := (products_local_iff lb ho hs (by omega) (.inl hmix)).mp
    ((products_iff_ih10 lb ho hs (by omega)).mpr (prod j u.1 hs hmix six fork))
  rw [Decided.fixed_eq227 lb ho hs (by omega)] at local_ok
  obtain ⟨dec,d⟩ := (Decided.full_iff227 lb ho hs (by omega)).mp local_ok
  let D := {Decided.data227 lb u.1 with dec := dec}
  have inp : Step.Input u.1 D ((n+83)/2) := Inside.input_of_rows par _ _ d
  have can : (setData u.1 D).Can (j+1+1) = fixedWords u.1 := by
    rw [setData_Can_succ, Decided.fixed_eq227 lb ho hs (by omega)]
    rfl
  have rels : ∀ i, i ≤ j+1+1 → (setData u.1 D).Rel i = (setData u.1 (withRoots u.1)).Rel i := by
    intro i hi
    by_cases eq : i = j+1+1
    · subst i
      rw [setData_rel_succ,setData_rel_succ]
      rfl
    rw [setData_rel_of_le u.1 D (by omega),setData_rel_of_le u.1 (withRoots u.1) (by omega)]
  refine ⟨D,inp,hmix.promote lb ho hs (by omega) can rels,six.promote lb ho hs (by omega) can rels,?_⟩
  letI : ForkActive u.1 := ⟨fork⟩
  intro F H R a S U b B E r full first last hb lt arm wide cap ss zone
  exact NearPay.step (hmix.promote lb ho hs (by omega) can rels) hn hs (by omega) can rels
    (res j u.1 (Step.finish par u.1 hs D inp) hs hmix six fork can rels) r full first last hb lt arm wide cap ss zone

#print axioms via_residue
end Burnside253.Paths.Hub
end

-- Burnside253/ReaderEdge
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! When an adjacent turn would need almost its full allowance of
twenty-one periods, subtract the part already touching the current site.
A separate intervening bar is handled by the zero-loss case. -/
namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k p q r j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
    {A B : Wd m} {I I' J J' K : Span}


theorem Side.gain_left_short (ed : Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (lt : I.start < J.start) (same : I.start = I'.start)
    (big : 31*p ≤ I.width) (changed : I.width < I'.width) :
    I'.width + I.contact J < I.width + 10*p + I'.contact J' := by
  have early := old.order (ed.bars sel hn).1 lt
  obtain ⟨L,U,R,a,S,X,G,Y,ready,corr,_,rfl,rfl,st,st',wd,_⟩ := ed
  obtain ⟨y,z,l,c,d,_,change,_,hc,_,_⟩ := ready.left_change_plus sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := old
  rw [st] at lt
  change I.stop < J.start + J.width at early
  rw [st,wd] at early
  obtain ⟨f,run,_,start,keep,_,_,unchanged⟩ := one_end_aux (r:=10) (by decide)
    change read cx lt early (by unfold Span.stop;omega)
  obtain ⟨⟨wide,_⟩,u,_,pu,sight⟩ := now
  have pos := x.pos
  have same_line := eq_of_one (run.common sight.toReads (l:=I.start) (r:=I.start+x.p)
    le_rfl same.ge (by omega) (by unfold Span.stop;omega)) pu.symm (by omega)
  subst u
  have stop := (run.coincide sight (by omega) (by unfold Span.stop;omega)).2
  by_cases short : I.stop < l
  · have := unchanged short
    unfold Span.stop at stop this
    omega
  have prev := change.oldCut
  have mid := change.newCut
  have side := change.newSide.bound cx
    (run.restrict (a:=l) (b:=min f c) (by omega) (by omega) (by omega))
    le_rfl (min_le_right ..)
  unfold Span.contact
  rw [st]
  unfold Span.stop at stop short ⊢
  omega

end Burnside253.Paths.Square

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open Descending (Chain live entry site flat State SetB)
open Square (Span Bar)
open Burnside253.Step (withRoots)
open Cube (patch)
variable {m n k N N' i j d r t π : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D D' : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ}
    {O O' Y : Config m} {P Q U U' X Z b c : Wd m}
    {A B : Chain} {g : Cube T D hn N p O} {f : Cube T D' hn N' p' O'}
local notation "cv" => T.toTower.cls k

variable {u v a e σ z c₀ w : ℕ} {V W F G R : Wd m} {H : Grid}

/-- On short readings, compare overlaps with the outgoing line in
the changed word. This replaces one period of the length estimate. -/
structure ReaderReserve (F : Roots (Fin m × Bool)) (X : Wd m) (c j t : ℕ)
    (x : Line (Fin m × Bool)) : Prop where
  far : c+52*x.p < t
  near : t < j+10*x.p
  gate : ∀ q I, Bar F X q I → 31*q ≤ I.width → c < I.start → t < I.start+10*x.p
  outer : ∀ y s u, F.family.current y → x ≠ y → Match x y s u →
    s ≤ c+32*x.p → s+u+10*x.p < t
  inner : ∀ y s u, F.family.current y → x ≠ y → Match x y s u →
    s ≤ c+22*x.p → s+u+20*x.p < t

def ReaderBound (F : Roots (Fin m × Bool)) (X : Wd m) (c j p : ℕ) : Prop :=
  c+52*p ≤ j ∨ ∀ x, F.family.current x → x.p=p → Reads X x c j →
    ∃ t, ReaderReserve F X c j t x

private theorem reserve_of_contact {F : Roots (Fin m × Bool)}
    {x z : Line (Fin m × Bool)} {c j t v : ℕ}
    (cx : F.family.current x) (cz : F.family.current z) (ne : x ≠ z)
    (agree : Match x z t v) (extended : c+63*x.p < t+v) (close : t < j+10*x.p)
    (early : ∀ q I, Bar F X q I → 31*q ≤ I.width → c < I.start → t < I.start+10*x.p) :
    ReaderReserve F X c j t x := by
  have short := (Geometry.overlap cx cz ne agree).1
  refine ⟨by omega,close,early,?_,?_⟩
  · intro y s u cy xy hit before
    have := Geometry.two_ends (j:=21) cx cy cz xy ne hit agree (by omega)
    omega
  · intro y s u cy xy hit before
    have := Geometry.two_ends (j:=31) cx cy cz xy ne hit agree (by omega)
    omega

private theorem Front.reserve_line {A B : Wd m} {I J : Span} {q d : ℕ}
    {x y : Line (Fin m × Bool)} (h : Front q d A B I J)
    (a : Run A x I.start I.stop) (b : Run B y J.start J.stop)
    (px : x.p=q) (py : y.p=q) (l : q ≤ I.width) (r : q ≤ J.width) : x=y := by
  have st := h.same
  have full := h.full
  rw [←st] at full
  refine eq_of_one (s:=I.start) (n:=q) ?_ (px.trans py.symm) px.le
  intro k lo hi
  have inside : k < I.start+10*q := by omega
  have e : A[k]? = B[k]? := by
    simpa only [List.getElem?_take_of_lt inside] using congrArg (fun w : Wd m => w[k]?) full
  rw [a.at_pos k lo (by unfold Span.stop;omega),b.at_pos k (by omega) (by unfold Span.stop;omega)] at e
  exact Option.some.inj e

set_option maxHeartbeats 800000 in
private theorem Cube.reader_reserve (g : Cube T D hn N p O) (on : On N i)
    {c : ℕ} (cover : (O.s i).start ≤ c) (room : c+42*p i < (O.s i).stop)
    (short : (O.s i).stop < c+52*p i)
    (gain : c+63*p i < (O.s i).start + g.w (patch i false false true) i) :
    ReaderBound (nextRoots T hn) O.w c (O.s i).stop (p i) := by
  rw [←Cube.updR i false false false true,Cube.base_patch] at gain
  have base : g.w zero i = (O.s i).width := by rw [Cube.w,g.start]
  have after : On N (i+1) := by
    by_contra neg
    have flat := g.flatR neg false false
    rw [←Cube.updR i false false false true,Cube.base_patch] at flat
    unfold Cube.w at gain
    rw [←flat,g.start] at gain
    unfold Span.stop at short
    omega
  let Y := g.v (Function.update zero (i+1) true)
  have s := g.next after (x:=zero) rfl
  rw [g.start] at s
  have h : Front (p i) (cost i (i+1) (p i)) O.w Y.w (O.s i) (Y.s i) := s.left _ on (by omega)
  have ord := (g.valid (Function.update zero (i+1) true)).toOrdered
  have old := g.pin_start.bar _ on
  have now : Bar (nextRoots T hn) Y.w (p i) (Y.s i) := ord.bar _ on
  have next : Bar (nextRoots T hn) Y.w (p (i+1)) (Y.s (i+1)) := ord.bar _ after
  have lt := g.pin_start.lt _ _ on after (by omega)
  have lt' : (Y.s i).start < (Y.s (i+1)).start := ord.lt _ _ on after (by omega)
  change c+63*p i < (O.s i).start+(Y.s i).width at gain
  have large : 31*p i ≤ (O.s i).width := by unfold Span.stop at room;omega
  have inc : (Y.s i).width+(O.s i).contact (O.s (i+1)) <
      (O.s i).width+10*p i+(Y.s i).contact (Y.s (i+1)) :=
    s.side.gain_left_short g.rules.selected old now lt h.same large
      (by unfold Span.stop at short;omega)
  have same := h.same
  have late := now.order next lt'
  have beyond : (Y.s (i+1)).start < (Y.s i).stop := by
    unfold Span.contact at inc
    unfold Span.stop at inc short ⊢
    omega
  have close : (Y.s (i+1)).start < (O.s i).stop + 10*p i := by
    unfold Span.contact at inc
    unfold Span.stop at inc beyond ⊢
    omega
  have early (q : ℕ) (I : Span) (guard : Bar (nextRoots T hn) O.w q I)
      (wide : 31*q ≤ I.width) (before : c < I.start) :
      (Y.s (i+1)).start < I.start+10*p i := by
    by_cases reverse : I.start < (O.s (i+1)).start
    · have shield : g.ShieldAt zero i (i+1) := by
        unfold ShieldAt
        rw [g.start]
        exact ⟨_,_,guard,Marked.of_long guard (by omega),.inl ⟨by omega,reverse⟩⟩
      have no := (g.flat_of_shield on after rfl shield).trans base
      change (Y.s i).width = (O.s i).width at no
      unfold Span.stop at short
      omega
    unfold Span.contact at inc
    unfold Span.stop at inc beyond
    omega
  obtain ⟨_,x,cx,px,oldRead⟩ := old
  have len := now.large
  obtain ⟨_,y,_,py,newRead⟩ := now
  have eq := Front.reserve_line h oldRead newRead px py (by omega) (by omega)
  subst y
  obtain ⟨_,z,cz,_,other⟩ := next
  have ne := newRead.distinct other lt' late beyond.le
  have agree := newRead.common other.toReads (l:=(Y.s (i+1)).start) (r:=(Y.s i).stop)
    lt'.le le_rfl le_rfl late.le
  right
  intro w cw pw read
  have eq : w=x := eq_of_one (read.common oldRead.toReads (l:=c) (r:=(O.s i).stop)
    le_rfl cover le_rfl le_rfl) (pw.trans px.symm) (by omega)
  subst w
  refine ⟨_,reserve_of_contact cx cz ne agree ?_ ?_ ?_⟩
  · unfold Span.stop at beyond ⊢
    omega
  · omega
  · rw [px]
    exact early

theorem Records.reader_guard (h : Records g A) (lb : 191 ≤ n)
    (on : On N i)
    (old : Geometry.Side (nextRoots T hn).family O.w (O.s i).stop π)
    (face : SingleFace T hn O (g.v (patch i false true false)) i π)
    (yes : Incoming.allow A n zero i true true = true) :
    ReaderBound (nextRoots T hn) O.w (max π (O.s (i+1)).start)
      (O.s (i+1)).stop (p (i+1)) := by
  let c := max π (O.s (i+1)).start
  by_cases long : c + 52*p (i+1) ≤ (O.s (i+1)).stop
  · exact .inl long
  obtain ⟨after,wide⟩ := h.reader216 lb on old face yes
  apply g.reader_reserve after (c:=c) (le_max_right ..) (by unfold c;omega) (by omega)
  by_contra! cut
  let e := 2*(O.s (i+1)).stop - (2*c + 84*p (i+1))
  have cap : ∀ l b, 2*(entry A (i+1)).F l false b + e ≤
      2*(entry A (i+1)).F l false false + 42*((entry A (i+1)).p : ℤ) := by
    intro l b
    have live' := h.isOn.mpr after
    rw [h.reading _ live',h.reading _ live',h.period _ live']
    have add := g.additive after false
    have base : g.w (patch (i+1) false false false) (i+1) = (O.s (i+1)).width := by
      rw [Cube.base_patch,Cube.w,g.start]
    unfold e
    unfold Span.stop at long wide ⊢
    cases l <;> cases b <;> omega
  have := (h.reader_strong lb on old face cap yes).2
  unfold e c at this
  omega

#print axioms Records.reader_guard


/-- A reading reaching 42 periods cannot end in a match with a second
line entered in the first 32 periods. -/
theorem ReaderBound.unique {F : Roots (Fin m × Bool)} {x y : Line (Fin m × Bool)}
    {c j s : ℕ} (h : ReaderBound F X c j x.p)
    (cx : F.family.current x) (rd : Reads X x c j) (cy : F.family.current y)
    (early : s ≤ c+32*x.p) (agree : Match x y s (j-s)) : x=y := by
  by_contra ne
  rcases h with long|hold
  · have := (Geometry.overlap cx cy ne agree).1
    have := x.pos
    omega
  obtain ⟨t,cost⟩ := hold x cx rfl rd
  have := cost.outer y s _ cy ne agree early
  have := cost.near
  omega

/-- A late maximal bar constrains both the starting point of the bar
and the preceding overlap. -/
theorem ReaderBound.approach {F : Roots (Fin m × Bool)} {x : Line (Fin m × Bool)}
    {c j q : ℕ} {I : Span} (h : ReaderBound F X c j x.p)
    (cx : F.family.current x) (rd : Reads X x c j)
    (bar : Bar F X q I) (len : 31*q ≤ I.width) (start : c < I.start) :
    c+52*x.p ≤ j ∨ c+42*x.p < I.start ∧
      ∀ y s u, F.family.current y → x ≠ y → Match x y s u →
        s ≤ c+22*x.p → s+u+10*x.p < I.start := by
  rcases h with long|hold
  · exact .inl long
  obtain ⟨t,cost⟩ := hold x cx rfl rd
  have := cost.gate _ _ bar len start
  have := cost.far
  refine .inr ⟨by omega,?_⟩
  intro y s u cy ne hit before
  have := cost.inner y s u cy ne hit before
  omega

end Burnside253.Paths.Track
end

-- Burnside253/SideGridSoft
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! Typed pieces of the soft window, including the literal equations
at both cancellations in the absorption case. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {H Y : Wd m}

def SoftFraction (T : TowerFull m n 10 0 (k : ℕ∞)) (B : Wd m) : Prop :=
  B = [] ∨ ∃ a, Selection.Root T k a ∧ FracPower a B

def SoftLayout (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (M : Wd m) : Prop :=
  ∃ A B C, M=A++B++C ∧ Sec72.Free (nextRoots T one).set 10 A ∧
    ((Sec72.Free (nextRoots T one).set 10 B ∧ SoftFraction T C) ∨
      (SoftFraction T B ∧ Sec72.Free (nextRoots T one).set 10 C))

/-- Free cancellation at the second node. In the first alternative
there is no further cancellation. The second alternative remembers
both occurrences of K', including reducedness after cancellation. -/
def SoftLoss (T : TowerFull m n 10 0 (k : ℕ∞))
    (P u Q a L H E₃ Z : Wd m) : Prop :=
  ∃ D₁ D₂ D₃ E₁ E₂ e t,
    (setData T (withRoots T)).toTower.Tri k D₁ D₂ D₃ ∧
    (setData T (withRoots T)).toTower.Tri k E₁ E₂ E₃ ∧
    P=L++e++D₁ ∧ D₃=H++t ∧ (H=[] ∨ e=[]) ∧
    ((e++t <+: E₁ ∧ Q=E₂++Z) ∨
      ∃ s K', s <:+ u ∧ s.length+n*a.length < u.length+10*a.length ∧
        e++t = E₁++K' ∧ s++Q=invRev K'++E₂++Z ∧
        FreeGroup.reduce ((L++H++E₁++K')++(s++Q)) = (L++H++E₁)++(E₂++Z) ∧
        ∃ v Y N A₁, (setData T (withRoots T)).TurnP1 k a P A₁ D₁ D₂ D₃ v Y ∧
          u=invRev v++s ∧ u <+: (List.replicate N a).flatten ∧ P++u++Q ∈ T.Can k ∧ 150 ≤ n)

/-- The three alternatives are literal deletion, ordinary type two,
and absorption (types three and four distinguished by H nonempty/empty). -/
def SoftParts (T : TowerFull m n 10 0 (k : ℕ∞))
    (P u Q a L M R : Wd m) : Prop :=
  (L=P ∧ R=Q ∧ u=(List.replicate n a).flatten++M ∧ FracPower a M) ∨
  (∃ V d₁ d₂ d₃ G e₁ e₂ e₃, TurnCompl n a u V ∧
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 P Q V L d₁ d₂ d₃ G e₁ e₂ e₃ R ∧
    M=d₃++G++e₃ ∧
    ((FracPower (invRev a) G ∧ n*a.length ≤ u.length+20*a.length+G.length) ∨
      (FracPower a G ∧ n*a.length ≤ u.length))) ∨
  (∃ H E₃ Y D, M=H++E₃++Y ∧ Y <:+ u ∧ Q=D++R ∧ (Y=[] ∨ D=[]) ∧
    n*a.length < u.length+20*a.length ∧ SoftLoss T P u Q a L H E₃ (Y++R))

def SoftSpans (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (P u Q a X : Wd m) : Prop :=
  ∃ L M R, X=L++M++R ∧ L <+: P ∧ R <:+ Q ∧ Seam (nextRoots T one) L M R ∧
    SoftParts T P u Q a L M R

/-- For an unprepared product, retain both sides, the common cancelled
tail and its reducedness witness. The last preparation turn otherwise
retains the two blocks x,y in the fixed operands. -/
def SoftShape (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X Z U M V : Wd m) : Prop :=
  (∃ D₁ D₂ K, Sec72.Free (nextRoots T one).set 10 M ∧
    Sec72.Free (nextRoots T one).set 10 D₁ ∧ Sec72.Free (nextRoots T one).set 10 D₂ ∧
    X=U++D₁++K ∧ Z=invRev K++D₂++V ∧ FreeGroup.reduce (X++Z)=(U++D₁)++(D₂++V)) ∨
  (∃ P x E y Q a, P++x <+: X ∧ y++Q <:+ Z ∧ Fits (roots (withRoots T) n) 62 E ∧
    Selection.Root T k a ∧ FracPower a (x++E++y) ∧
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q ∧
    SoftParts T P (x++E++y) Q a U M V)

theorem soft_nil : Sec72.Free (nextRoots T one).set 10 [] := by
  intro a ha bad
  have := ((nextRoots T one).primitive _ ha).length_pos
  have ll := bad.length_le
  rw [length_flatten_replicate,List.length_nil] at ll
  omega

theorem soft_side (side : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Side A) :
    Sec72.Free (nextRoots T one).set 10 A := by
  rw [nextRoots_ctx T (withRoots T) one rfl]
  exact (selected_axioms one (D:=withRoots T) rfl).side_runs A side

theorem SoftParts.layout (h : SoftParts T P U Q a L M R)
    (rt : Selection.Root T k a) (fr : FracPower a U) : SoftLayout T one M := by
  rcases h with ⟨_,_,_,f⟩ | ⟨_,_,_,_,G,_,_,_,_,cut,rfl,s⟩ |
    ⟨H,E₃,Y,D,rfl,sy,_,_,_,d₁,d₂,d₃,e₁,e₂,e,t,td,te,_,eq,_⟩
  · exact ⟨[],M,[],by simp,soft_nil,.inr ⟨.inr ⟨_,rt,f⟩,soft_nil⟩⟩
  · refine ⟨_,_,_,rfl,soft_side ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩,
      .inr ⟨.inr ?_,soft_side ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩⟩⟩
    rcases s with s|s
    · exact ⟨_,rt.inverse le_rfl,s.1⟩
    · exact ⟨_,rt,s.1⟩
  refine ⟨_,_,_,rfl,?_,.inl ⟨soft_side ⟨_,_,_,te,.inr (.inr rfl)⟩,
    .inr ⟨a,rt,Sec72.fracPower_infix fr sy.isInfix⟩⟩⟩
  intro b hb sub
  exact soft_side (one:=one) (A:=d₃) ⟨_,_,_,td,.inr (.inr rfl)⟩ _ hb
    (sub.trans (show H <+: d₃ from ⟨_,eq.symm⟩).isInfix)

theorem SoftShape.layout (h : SoftShape T one X Z U M V) : SoftLayout T one M := by
  rcases h with ⟨_,_,_,f,_⟩ | ⟨_,_,_,_,_,_,_,_,_,rt,fr,_,parts⟩
  · exact ⟨[],M,[],by simp,soft_nil,.inl ⟨f,.inl rfl⟩⟩
  exact parts.layout rt fr

end Burnside253.Paths.Track
end

-- Burnside253/SideGridReader
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! The part of the actual operand reading up to the inner edge of the
arm is on the cyclic stream and consumes strictly less than twelve periods. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

def ArmReader (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (X U : Wd m) : Prop :=
  ∃ z i j, (nextRoots T one).family.current z ∧ Reads X z i j ∧
    i < U.length ∧ U.length < i+12*z.p ∧ (U.length+34*z.p ≤ j ∨ ReaderBound (nextRoots T one) X i j z.p) ∧ 2*i+84*z.p ≤ 2*j

end Burnside253.Paths.Track
end

-- Burnside253/SideGridSoftCut
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Refine Section44b retaining reducedness and both equations of the
second cancellation. -/
namespace BurnsideOdd
variable {m n τ δ : ℕ} {R : ℕ∞}
namespace Tower
theorem soft_ih10_ge (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {P W Q : Wd m}
    (h1 : P ++ W ∈ T.Can i) (h2 : FreeGroup.invRev W ++ Q ∈ T.Can i) :
    ∃ x A' D₁ D₂ D₃ B' : Wd m, T.Tri i D₁ D₂ D₃ ∧ P = A' ++ D₁ ++ x ∧
      Q = FreeGroup.invRev x ++ D₂ ++ B' ∧
      FreeGroup.reduce (P++Q) = (A'++D₁)++(D₂++B') ∧
      T.can i ((P ++ W) ++ (FreeGroup.invRev W ++ Q)) = A' ++ D₃ ++ B' := by
  obtain ⟨A', D₁, D₂, D₃, B', X, tri, eA, eB, ered, ecan⟩ := T.ih10_exists hi h1 h2
  have hred : FreeGroup.reduce ((P ++ W) ++ (FreeGroup.invRev W ++ Q)) =
      FreeGroup.reduce (P ++ Q) := by
    apply FreeGroup.reduce.sound
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  have hle : (FreeGroup.reduce (P ++ Q)).length ≤ (P ++ Q).length :=
    FreeGroup.reduce.red.length_le
  rw [← hred, ered] at hle
  have l1 := congrArg List.length eA
  have l2 := congrArg List.length eB
  simp only [List.length_append, FreeGroup.invRev_length] at hle l1 l2
  have hWX : W <:+ X :=
    List.suffix_of_suffix_length_le (List.suffix_append P W) (by rw [eA]; exact List.suffix_append _ _)
      (by omega)
  obtain ⟨x, hx⟩ := hWX
  refine ⟨x, A', D₁, D₂, D₃, B', tri, ?_, ?_, hred.symm.trans ered, ecan⟩
  · rw [← hx, ← List.append_assoc] at eA
    exact List.append_cancel_right eA
  · rw [← hx, FreeGroup.invRev_append] at eB
    simp only [List.append_assoc] at eB
    have e2 := List.append_cancel_left eB
    simpa only [List.append_assoc] using e2


end Tower

namespace TowerFull
variable {T : TowerFull m n τ δ R} {i : ℕ} {a L A₁ D₁ D₂ D₃ v₀ Y : Wd m}
theorem TurnP1.soft_caseB (hi : (i : ℕ∞) ≤ R) (P : T.TurnP1 i a L A₁ D₁ D₂ D₃ v₀ Y) {u Rr s : Wd m}
    (hpre : (List.replicate τ a).flatten <+: u) (hA : L ++ u ++ Rr ∈ T.Can i)
    (hs : u = FreeGroup.invRev v₀ ++ s) :
    ∃ x A' E₁ E₂ E₃ B' : Wd m, T.toTower.Tri i E₁ E₂ E₃ ∧ A₁ ++ D₃ = A' ++ E₁ ++ x ∧
      s ++ Rr = FreeGroup.invRev x ++ E₂ ++ B' ∧
      FreeGroup.reduce ((A₁++D₃)++(s++Rr)) = (A'++E₁)++(E₂++B') ∧
      T.can i (L ++ (List.replicate n (FreeGroup.invRev a)).flatten ++ u ++ Rr) =
        A' ++ E₃ ++ B' := by
  obtain ⟨hZ3, hcan⟩ := P.hZ3 u Rr hpre hA
  have h1 : (A₁ ++ D₃) ++ (v₀ ++ FreeGroup.invRev Y) ∈ T.Can i := by
    simpa only [List.append_assoc] using P.hZ
  have h2 : FreeGroup.invRev (v₀ ++ FreeGroup.invRev Y) ++ (s ++ Rr) ∈ T.Can i := by
    rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev]
    rw [hs] at hZ3
    simpa only [List.append_assoc] using hZ3
  obtain ⟨x, A', E₁, E₂, E₃, B', tri, hP, hQ, red, hc⟩ := T.toTower.soft_ih10_ge hi h1 h2
  refine ⟨x, A', E₁, E₂, E₃, B', tri, hP, hQ, red, ?_⟩
  have e : (A₁ ++ D₃ ++ v₀ ++ FreeGroup.invRev Y) ++ (Y ++ u ++ Rr) =
      ((A₁ ++ D₃) ++ (v₀ ++ FreeGroup.invRev Y)) ++
        (FreeGroup.invRev (v₀ ++ FreeGroup.invRev Y) ++ (s ++ Rr)) := by
    rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev, hs]
    simp only [List.append_assoc]
  rw [hcan, e]
  exact hc


end TowerFull
end BurnsideOdd

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

theorem absorb_split {D₁ D₃ K A' : Wd m}
    (same : A++D₃=A'++K) (lp : P=A++D₁) :
    ∃ L H e t, A'=L++H ∧ P=L++e++D₁ ∧ D₃=H++t ∧
      (H=[] ∨ e=[]) ∧ e++t=K := by
  rcases List.append_eq_append_iff.mp same with ⟨H,h,j⟩|⟨e,h,j⟩
  · exact ⟨A,H,[],K,h,by simpa using lp,j,.inr rfl,by simp⟩
  · exact ⟨A',[],e,D₃,by simp,by rw [lp,h],by simp,.inl rfl,j.symm⟩


theorem soft_cut {T₀ : TowerFull m n 10 0 (k : ℕ∞)}
    {L u R v : Wd m} {N : ℕ}
    (hn : 150 ≤ n) (rt : Selection.Root T₀ k a) (can : L++u++R ∈ T₀.Can k)
    (occ : ((setData T₀ (withRoots T₀)).toTower.ctxS (k+1) 10).MaxOcc L u R)
    (hu : u <+: (List.replicate N a).flatten)
    (hτu : 10*a.length ≤ u.length) (hv : TurnCompl n a u v) :
    (∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R',
      ((setData T₀ (withRoots T₀)).toTower.ctxS (k+1) 10).Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') ∨
    (∃ L' H E₃ Z, T₀.can k (L++v++R) = L'++(H++E₃)++Z ∧ TurnTail n 10 a u R Z ∧
      n*a.length < u.length+20*a.length ∧ SoftLoss T₀ L u R a L' H E₃ Z) := by
  let T := setData T₀ (withRoots T₀)
  let τ := 10
  let i := k
  have pos : 1 ≤ n := by omega
  have sel : (withRoots T₀).Rel = Selection.nextRel T₀ k := rfl
  have ha := (at_root sel pos).mpr rt
  have hA : L++u++R ∈ T.Can k := by
    unfold T;rw [setData_Can_of_le T₀ (withRoots T₀) le_rfl];exact can
  have hi : (i : ℕ∞) ≤ (k : ℕ∞) := le_rfl
  have h3 := selected_ih3 T₀ (withRoots T₀) pos sel
  have hS := T.toTower.sideFree_zero k h3
  have hτn : τ ≤ n := by unfold τ;omega
  have hmL : ∀ (L₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → ¬ FracPower a ([c] ++ u) := by
    intro X c h f
    have := (occ.2 [c] [] X R h (by simp) ⟨a,ha,by simpa using f⟩).1
    contradiction
  have hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), R = [c] ++ R₀ → ¬ FracPower a (u ++ [c]) := by
    intro X c h f
    have := (occ.2 [] [c] L X (by simp) h ⟨a,ha,by simpa using f⟩).2
    contradiction
  rcases lt_or_ge (n*a.length) (u.length+20*a.length) with price|low
  swap
  · rcases hv with eq|eq
    · let S := invRev v
      have e : v = invRev S := FreeGroup.invRev_invRev.symm
      have hc : (T.toTower.ctxS (k+1) 10).IsCompl a u v :=
        ⟨S,eq,by exact (show winv TowerGlue.linv S = v from by rw [TowerGlue.winv_linv];exact e.symm).symm⟩
      exact .inl ((selected_axioms pos sel).lemma_4_25 a ha L u R v hA occ hc hτu (by change u.length+2*(10*a.length) ≤ n*a.length;omega))
    have := rt.prim.length_pos
    rw [eq,List.length_append,length_flatten_replicate] at low;omega
  obtain ⟨hal, hn, hpr, hcr, hrel⟩ := T.toTower.root_facts h3 ha
  have hul : u.length ≤ N * a.length := by
    have h := hu.length_le
    rw [length_flatten_replicate] at h
    exact h
  have hτN : τ ≤ N := Nat.le_of_mul_le_mul_right (by omega) hal
  have hpre : (List.replicate τ a).flatten <+: u :=
    List.prefix_of_prefix_length_le (TowerFull.pow_prefix_le hτN) hu
      (by rw [length_flatten_replicate]; exact hτu)
  have hcanv := T.can_turn_eq hi (L := L) (Rr := R) hv
  have hmL' : ∀ (L₀ a₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → a ≠ a₀ ++ [c] := by
    intro L₀ a₀ c hL hac
    apply hmL L₀ c hL
    obtain ⟨t, ht⟩ := hu
    refine ⟨N + 1, a₀, t, ?_⟩
    rw [List.replicate_succ, List.flatten_cons, ← ht, hac]
    simp only [List.append_assoc]
  obtain ⟨u₁, hu₁⟩ := hpre
  have hLw : L ++ (List.replicate τ a).flatten ++ (u₁ ++ R) ∈ T.Can i := by
    rw [← hu₁] at hA
    simpa only [List.append_assoc] using hA
  have hpre : (List.replicate τ a).flatten <+: u := ⟨u₁, hu₁⟩
  obtain ⟨A₁, D₁, D₂, D₃, v₀, Y, P⟩ := T.turnP1_exists hi h3 hS hτn ha hLw hmL'
  have hlen := P.len
  have hD₂ := P.hD₂
  rcases Nat.lt_or_ge u.length v₀.length with hlt | hge
  ·
    have hpu : u <+: FreeGroup.invRev v₀ :=
      S44b.prefix_pow_comparable hu P.inv_v₀ (by rw [FreeGroup.invRev_length]; omega)
    obtain ⟨t, ht⟩ := hpu
    have htl : u.length + t.length = v₀.length := by
      have := congrArg List.length ht
      rw [List.length_append, FreeGroup.invRev_length] at this
      exact this
    have htne : t ≠ [] := by
      intro e
      rw [e] at htl
      simp only [List.length_nil] at htl
      omega
    obtain ⟨A', E₁, E₂, E₃, B', triE, hRE, hPE, hc⟩ := P.caseA hi hpre hA hmR ht htne
    have hres : T.can i (L ++ v ++ R) = A' ++ E₃ ++ B' := hcanv.trans hc
    have htl' : (FreeGroup.invRev t).length = t.length := FreeGroup.invRev_length
    rcases Nat.lt_or_ge E₁.length t.length with hE | hE
    ·
      left
      have hEs : E₁ <:+ FreeGroup.invRev t :=
        List.suffix_of_suffix_length_le (by rw [hPE]; exact List.suffix_append _ _)
          (List.suffix_append _ _) (by omega)
      obtain ⟨v', hv'⟩ := hEs
      have hv'l : v'.length + E₁.length = t.length := by
        have := congrArg List.length hv'
        rw [List.length_append] at this
        omega
      have hv'ne : v' ≠ [] := by
        intro e
        rw [e] at hv'l
        simp only [List.length_nil] at hv'l
        omega
      have hA'e : A' = A₁ ++ D₃ ++ v' := by
        rw [← hv', ← List.append_assoc] at hPE
        exact (List.append_cancel_right hPE).symm
      have hvD : v = D₂ ++ v' ++ E₁ := by
        rcases hv with hv | hv
        · have hb := Tower.invRev_pow_eq hv
          rw [FreeGroup.invRev_invRev] at hb
          have hv₀ : v₀ = FreeGroup.invRev t ++ FreeGroup.invRev u := by
            have h := congrArg FreeGroup.invRev ht
            rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev] at h
            exact h.symm
          have h5 := P.hv₀
          rw [hb, hv₀, ← hv'] at h5
          simp only [← List.append_assoc] at h5
          exact (List.append_cancel_right h5).symm
        · exfalso
          have := congrArg List.length hv
          rw [List.length_append, length_flatten_replicate] at this
          omega
      exact ⟨A₁, D₁, D₂, D₃, v', E₁, E₂, E₃, B',
        ⟨P.hL, hRE, hvD, by rw [hA'e] at hres;exact hres, hv'ne, P.tri, triE⟩⟩
    ·
      right
      have hts : FreeGroup.invRev t <:+ E₁ :=
        List.suffix_of_suffix_length_le (List.suffix_append _ _)
          (by rw [hPE]; exact List.suffix_append _ _) (by omega)
      obtain ⟨e, he⟩ := hts
      have hAe : A₁ ++ D₃ = A' ++ e := by
        rw [← he, ← List.append_assoc] at hPE
        exact List.append_cancel_right hPE
      have tail : TurnTail n τ a u R B' :=
        ⟨[], List.nil_suffix, Or.inl rfl, by rw [hRE, List.nil_append]; exact List.suffix_append _ _⟩
      obtain ⟨L',H,K,t',eqL,lp,ld,opt,kk⟩ := absorb_split hAe P.hL
      have same : T.can i (L++v++R) = T₀.can k (L++v++R) :=
        congrFun (setData_can_of_le T₀ (withRoots T₀) le_rfl) _
      refine ⟨L',H,E₃,B',by rw [←same,hres,eqL,List.append_assoc L' H E₃],tail,price,
        D₁,D₂,D₃,E₁,E₂,K,t',P.tri,triE,lp,ld,opt,.inl ⟨?_,hRE⟩⟩
      exact ⟨_,by rw [kk];exact he⟩
  ·
    right
    have hpv : FreeGroup.invRev v₀ <+: u :=
      S44b.prefix_pow_comparable P.inv_v₀ hu (by rw [FreeGroup.invRev_length]; omega)
    obtain ⟨s, hs⟩ := hpv
    have hsl : v₀.length + s.length = u.length := by
      have := congrArg List.length hs
      rw [List.length_append, FreeGroup.invRev_length] at this
      exact this
    obtain ⟨x, A', E₁, E₂, E₃, B', triE, hPE, hQE, red, hc⟩ := P.soft_caseB hi hpre hA hs.symm
    have hres : T.can i (L ++ v ++ R) = A' ++ E₃ ++ B' := hcanv.trans hc
    have tail : TurnTail n τ a u R B' :=
      ⟨s, ⟨_, hs⟩, Or.inr (by omega), ⟨FreeGroup.invRev x ++ E₂, hQE.symm⟩⟩
    have join : A₁++D₃=A'++(E₁++x) := by rw [hPE,List.append_assoc]
    obtain ⟨L',H,K,t',eqL,lp,ld,opt,kk⟩ := absorb_split join P.hL
    have same : T.can i (L++v++R) = T₀.can k (L++v++R) :=
      congrFun (setData_can_of_le T₀ (withRoots T₀) le_rfl) _
    refine ⟨L',H,E₃,B',by rw [←same,hres,eqL,List.append_assoc L' H E₃],tail,price,
      D₁,D₂,D₃,E₁,E₂,K,t',P.tri,triE,lp,ld,opt,.inr ⟨s,x,⟨_,hs⟩,by omega,kk,hQE,?_,v₀,Y,N,A₁,P,hs.symm,hu,can,by omega⟩⟩
    rwa [←eqL,←hPE]

end Burnside253.Paths.Track
end

-- Burnside253/SideSoftSeam
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! A seam with two free pieces and a fractional piece cannot
cover all four consecutive copied marks. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
variable {m n k i j c d π : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {O Y : Config m}
    {P Q a F G W A B C U M V L R X Z : Wd m}

namespace GridSlice
variable (sl : GridSlice O.w Y.w c π d)
    (mark : CyclicMark T one W a P Q i) (eq : Y.w = F++ten W++G)
    (word : O.w = L++A++R)
include sl mark eq word

theorem free_piece (small : Sec72.Free (nextRoots T one).set 10 A)
    (idx : j < (mark.sheet F.length).size) (lo : c ≤ (mark.sheet F.length).lo j)
    (hi : (mark.sheet F.length).hi j ≤ d)
    (start : L.length ≤ π+((mark.sheet F.length).lo j-c)) :
    L.length+A.length < π+((mark.sheet F.length).hi j-c) := by
  by_contra! last
  obtain ⟨b,sel,_,R',_,_,text⟩ := mark.phase_root
  obtain ⟨t,l,u,lit⟩ := sl.literal (mark.cells eq)
    (show ten b <:+: P from (show ten b <+: P from ⟨R',text.symm⟩).isInfix) idx lo hi
  have sub : Transport.part O.w L.length (L.length+A.length) = A := by
    rw [Transport.part,Nat.add_sub_cancel_left,word,List.append_assoc,List.drop_left,List.take_left]
  apply small b sel
  change ten b <:+: A
  rw [← lit,Transport.part,Nat.add_sub_cancel_left,
    Transport.phase_eq O.w (show L.length ≤ t by omega)
      (show t+(ten b).length ≤ L.length+A.length by omega),sub]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem frac_piece (hw : Primitive W) (endp : d ≤ F.length+10*W.length)
    (frac : SoftFraction T A)
    (lo : c ≤ (mark.sheet F.length).lo j) (hi : (mark.sheet F.length).hi (j+1) ≤ d)
    (start : L.length ≤ π+((mark.sheet F.length).lo j-c)) :
    L.length+A.length < π+((mark.sheet F.length).hi (j+1)-c) := by
  rcases frac with rfl|⟨b,sel,pw⟩
  · have gap := next_cell (mark.sheet F.length) j
    have pos := (mark.sheet F.length).pos
    unfold Grid.hi at gap ⊢
    rw [List.length_nil];omega
  obtain ⟨v,rd⟩ := (frac_iff sel.prim L A R).mp pw
  rw [←word] at rd
  exact lt_of_not_ge (sl.soft_blocked mark hw eq endp lo hi
    (show (nextRoots T one).family.current (lineOf b sel.prim v) from ⟨_,sel,v,rfl⟩) rd start)

end GridSlice

theorem SoftLayout.arm (layout : SoftLayout T one M)
    (sl : GridSlice O.w Y.w c π d) (mark : CyclicMark T one W a P Q i)
    (eq : Y.w = F++ten W++G) (word : O.w = U++M++V)
    (hw : Primitive W) (endp : d ≤ F.length+10*W.length)
    (idx : j+3 < (mark.sheet F.length).size) (lo : c ≤ (mark.sheet F.length).lo j)
    (hi : (mark.sheet F.length).hi (j+3) ≤ d) :
    π+((mark.sheet F.length).lo j-c) < U.length ∨
      U.length+M.length < π+((mark.sheet F.length).hi (j+3)-c) := by
  by_cases left : π+((mark.sheet F.length).lo j-c) < U.length
  · exact .inl left
  right
  obtain ⟨A,B,C,parts,free,h⟩ := layout
  let H := mark.sheet F.length
  have n₀ := next_cell H j
  have n₁ : H.hi (j+1) ≤ H.lo (j+2) := next_cell H (j+1)
  have n₂ : H.hi (j+2) ≤ H.lo (j+3) := next_cell H (j+2)
  have le (i : ℕ) : H.lo i ≤ H.hi i := Nat.le_add_right ..
  have := le j
  have := le (j+1)
  have := le (j+2)
  have := le (j+3)
  change j+3 < H.size at idx
  change c ≤ H.lo j at lo
  change H.hi (j+3) ≤ d at hi
  have first := sl.free_piece (j:=j) (L:=U) (R:=B++C++V) mark eq
    (by simp only [word,parts,List.append_assoc]) free (by change j < H.size;omega) lo
    (by change H.hi j ≤ d;omega) (le_of_not_gt left)
  change U.length+A.length < π+(H.hi j-c) at first
  have wb : O.w = U++A++B++(C++V) := by simp only [word,parts,List.append_assoc]
  have wc : O.w = (U++A++B)++C++V := by simp only [word,parts,List.append_assoc]
  have sm : U.length+M.length = (U++A++B).length+C.length := by
    rw [parts];simp only [List.length_append];omega
  have sb : (U++A).length ≤ π+(H.lo (j+1)-c) := by rw [List.length_append];omega
  rw [sm]
  rcases h with ⟨fb,fc⟩|⟨fb,fc⟩
  · have b := sl.free_piece (j:=j+1) mark eq wb fb (by change j+1 < H.size;omega)
      (by change c ≤ H.lo (j+1);omega) (by change H.hi (j+1) ≤ d;omega) sb
    apply sl.frac_piece (j:=j+2) mark eq wc hw endp fc (by change c ≤ H.lo (j+2);omega) hi
    change _ < π+(H.hi (j+1)-c) at b
    change _ ≤ π+(H.lo (j+2)-c)
    rw [List.length_append];omega
  have b := sl.frac_piece (j:=j+1) mark eq wb hw endp fb
    (by change c ≤ H.lo (j+1);omega) (by change H.hi (j+2) ≤ d;omega) sb
  apply sl.free_piece mark eq wc fc idx (by change c ≤ H.lo (j+3);omega) hi
  change _ < π+(H.hi (j+2)-c) at b
  change _ ≤ π+(H.lo (j+3)-c)
  rw [List.length_append];omega

end Burnside253.Paths.Track
end

-- Burnside253/SideGridReaders
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

theorem ArmReader.blocked (reader : ArmReader T one X U)
    (fixed : P++x <+: X)
    (gap : P=U++D) (small : Fits (nextRoots T one).set 40 D)
    (mx : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (root : Selection.Root T k a) (pw : FracPower a (x++E++y))
    (wide : 11*a.length ≤ x.length) : False := by
  obtain ⟨z,i,j,cz,r,early,first,cost,big⟩ := reader
  obtain ⟨R,e⟩ := fixed
  have rr : Reads (U++D++(x++R)) z i j := by
    rw [←List.append_assoc,←gap,e]
    exact r
  have second := inside small cz rr
  have len : P.length = U.length+D.length := by rw [gap,List.length_append]
  have pos := z.pos
  have beyond : P.length+10*z.p < j := by omega
  obtain ⟨u,cu,pu,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) one rfl)
    mx ((at_root (D:=withRoots T) rfl one).mpr root) pw
  have same : SamePrefix X (P++(x++E++y)++Q) (P.length+x.length) := by
    intro t lt
    have b : t < (P++x).length := by rwa [List.length_append]
    have e' : P++(x++E++y)++Q = (P++x)++(E++y++Q) := by simp only [List.append_assoc]
    rw [← e,e',List.getElem?_append_left b,List.getElem?_append_left b]
  have p0 := u.pos
  have rd' := (r.restrict (a:=i) (b:=min j (P.length+x.length))
    le_rfl (by omega) (by omega)).copy same (by omega) (by simp only [List.length_append];omega)
  have agree : Match u z P.length (min j (P.length+x.length) - P.length) :=
    run.common rd' le_rfl (by omega) (by simp only [List.length_append];omega) le_rfl
  have uz : u=z := by
    by_contra ne
    have o := Geometry.overlap cu cz ne agree
    have o' := Geometry.overlap cz cu (Ne.symm ne) agree.symm
    rcases cost with long|guard
    · omega
    rw [min_eq_left (show j ≤ P.length+x.length by omega)] at agree
    exact ne (guard.unique cz r cu (by omega) agree.symm).symm
  subst z
  have := run.contains rd' (by simp only [List.length_append];omega) (by omega)
  omega


theorem ArmReader.unguarded (reader : ArmReader T one X U) (wall : GridGuard T one X U) : False := by
  obtain ⟨P,x,D,E,y,Q,a,fixed,gap,small,mx,root,pw,wide⟩ := wall
  exact reader.blocked fixed gap (small.mono (by decide)) mx root pw wide

theorem ArmReader.blocked_right (reader : ArmReader T one (invRev Z) (invRev V))
    (fixed : y++Q <:+ Z)
    (gap : Q=D++V) (small : Fits (nextRoots T one).set 40 D)
    (mx : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (root : Selection.Root T k a) (pw : FracPower a (x++E++y))
    (wide : 11*a.length ≤ y.length) : False := by
  have hf : Fits (nextRoots T one).set 40 (invRev D) := by
    intro b hb R sub f
    have hh := small _ (hb.inverse le_rfl) _ (infix_invRev sub) (fracPower_invRev f)
    simpa only [FreeGroup.invRev_length,FreeGroup.invRev_invRev] using hh
  have rev := reverse_occ one rfl mx
  have fv := fracPower_invRev pw
  rw [FreeGroup.invRev_append,FreeGroup.invRev_append,← List.append_assoc] at rev fv
  refine reader.blocked ?_ ?_ hf rev (root.inverse le_rfl) fv
    (by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];exact wide)
  · obtain ⟨J,eq⟩ := fixed
    exact ⟨invRev J,by rw [←eq,FreeGroup.invRev_append,FreeGroup.invRev_append]⟩
  · rw [gap,FreeGroup.invRev_append]

theorem side_fit60 (f : Sec72.Free (nextRoots T one).set 10 D) :
    Fits (nextRoots T one).set 20 D := by
  intro b hb W h fr
  have := Sec72.Free.bnd (nextRoots T one).rotate hb f W h fr
  omega

end Burnside253.Paths.Track
end

-- Burnside253/SideGridReadersJoint
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Readers on a common cancelled tail force one additional cancellation. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {K : Wd m}

theorem ArmReader.reaches_tail (reader : ArmReader T one (U++D++K) U)
    (fit : Fits (nextRoots T one).set 40 D) :
    ∃ x B δ, (nextRoots T one).family.current x ∧ U++D = B++[x.letter 0] ∧
      (∀ t, t < δ → K[t]? = some (x.letter (1+t))) ∧
      ∀ y, (nextRoots T one).family.current y → Match x y 1 δ → x=y := by
  obtain ⟨z,i,j,cz,r,early,first,cost,big⟩ := reader
  have left := inside fit cz r
  have pos := z.pos
  have bound : (U++D).length+10*z.p < j := by rw [List.length_append];omega
  have st : i < (U++D).length := by rw [List.length_append];omega
  obtain ⟨x,cx,px,al⟩ := (nextRoots T one).translate cz ((U++D).length-1) 0
  simp only [Nat.zero_add] at al
  have last : ∃ B, U++D=B++[x.letter 0] := by
    have f := r.at_pos ((U++D).length-1) (by omega) (by omega)
    rw [List.getElem?_append_left (by omega),← Nat.add_zero ((U++D).length-1),←al] at f
    rw [Nat.add_zero] at f
    rcases List.eq_nil_or_concat (U++D) with e|⟨B,b,e⟩
    · rw [e,List.length_nil] at st;omega
    · rw [e,List.concat_eq_append] at f ⊢
      simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel,
        List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,
        Option.some.injEq] at f
      exact ⟨B,by rw [f]⟩
  obtain ⟨B,eq⟩ := last
  let δ := j-(U++D).length
  refine ⟨x,B,δ,cx,eq,?_,?_⟩
  · intro t lt
    have f := r.at_pos ((U++D).length+t) (by omega) (by unfold δ at lt;omega)
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at f
    rw [al,show (U++D).length-1+(1+t)=(U++D).length+t by omega]
    exact f
  intro y cy match₁
  rcases cost with long|reserve
  · by_contra ne
    have := (Geometry.overlap cx cy ne match₁).1
    unfold δ at this
    rw [List.length_append] at this
    omega
  obtain ⟨w,cw,_,eqw⟩ := (nextRoots T one).translate cy 0 ((U++D).length-1)
  simp only [Nat.zero_add] at eqw
  have same : z=w := by
    apply reserve.unique cz r cw (s:=(U++D).length) (by rw [List.length_append];omega)
    intro t lo hi
    have period := match₁ (1+(t-(U++D).length)) (by omega) (by unfold δ;omega)
    rw [al,←eqw,show (U++D).length-1+(1+(t-(U++D).length))=t by omega] at period
    exact period
  apply Line.ext
  intro t
  rw [al,same,eqw]

theorem ArmReader.no_common (left : ArmReader T one (U++A++K) U)
    (right : ArmReader T one (V++B++K) V)
    (fa : Fits (nextRoots T one).set 40 A)
    (fb : Fits (nextRoots T one).set 40 B)
    (red : FreeGroup.reduce ((U++A)++invRev (V++B)) = (U++A)++invRev (V++B)) :
    False := by
  obtain ⟨u,J,a₁,cu,ea,f,un⟩ := left.reaches_tail fa
  obtain ⟨v,H,a₂,cv,eb,g,vn⟩ := right.reaches_tail fb
  have same : Match u v 1 (min a₁ a₂) := by
    intro t low hi
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le low
    exact Option.some.inj ((f r (by omega)).symm.trans (g r (by omega)))
  have eq : u=v := by
    rcases le_total a₁ a₂ with a|a
    · rw [min_eq_left a] at same
      exact un v cv same
    · rw [min_eq_right a] at same
      exact (vn u cu same.symm).symm
  subst v
  rw [ea,eb,FreeGroup.invRev_append] at red
  have drop : FreeGroup.reduce ((J++[u.letter 0])++(invRev [u.letter 0]++invRev H)) =
      FreeGroup.reduce (J++invRev H) := by
    apply FreeGroup.reduce.sound
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  have small : (FreeGroup.reduce (J++invRev H)).length ≤ (J++invRev H).length :=
    FreeGroup.reduce.red.length_le
  rw [drop] at red
  rw [red] at small
  simp only [List.length_append,FreeGroup.invRev_length,List.length_singleton] at small
  omega

theorem ArmReader.no_initial (left : ArmReader T one X U)
    (right : ArmReader T one (invRev Z) (invRev V))
    (fa : Sec72.Free (nextRoots T one).set 10 A)
    (fb : Sec72.Free (nextRoots T one).set 10 B)
    (px : X=U++A++K) (qz : Z=invRev K++B++V)
    (red : FreeGroup.reduce (X++Z) = (U++A)++(B++V)) : False := by
  rw [px] at left
  rw [qz,FreeGroup.invRev_append,FreeGroup.invRev_append,FreeGroup.invRev_invRev,
    ←List.append_assoc] at right
  have f : Fits (nextRoots T one).set 40 (invRev B) := by
    intro b hb R sub fr
    have hh := (side_fit60 fb).mono (by decide : 20 ≤ 40) _
      (hb.inverse le_rfl) _ (infix_invRev sub) (fracPower_invRev fr)
    simpa only [FreeGroup.invRev_length,FreeGroup.invRev_invRev] using hh
  refine left.no_common right ((side_fit60 fa).mono (by decide)) f ?_
  rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,FreeGroup.invRev_invRev]
  refine Eq.trans ?_ red
  apply FreeGroup.reduce.sound
  rw [px,qz]
  simp only [← FreeGroup.mul_mk,← FreeGroup.inv_mk]
  group

end Burnside253.Paths.Track
end

-- Burnside253/SideGridReadersTail
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {K : Wd m}
theorem reader_end {z : Line (Fin m × Bool)} {j : ℕ}
    (cz : (nextRoots T one).family.current z) (r : Reads X z i j) (early : i < P.length)
    (fixed : P++x <+: X)
    (mx : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (root : Selection.Root T k a) (pw : FracPower a (x++E++y))
    (wide : 11*a.length ≤ x.length) : j < P.length+11*z.p := by
  obtain ⟨R,e⟩ := fixed
  have pos := z.pos
  by_contra! beyond
  obtain ⟨u,cu,pu,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) one rfl)
    mx ((at_root (D:=withRoots T) rfl one).mpr root) pw
  have same : SamePrefix X (P++(x++E++y)++Q) (P.length+x.length) := by
    intro t lt
    have b : t < (P++x).length := by rwa [List.length_append]
    have e' : P++(x++E++y)++Q = (P++x)++(E++y++Q) := by simp only [List.append_assoc]
    rw [← e,e',List.getElem?_append_left b,List.getElem?_append_left b]
  have p0 := u.pos
  have rd' := (r.restrict (a:=i) (b:=min j (P.length+x.length))
    le_rfl (by omega) (by omega)).copy same (by omega) (by simp only [List.length_append];omega)
  have agree : Match u z P.length (min j (P.length+x.length) - P.length) :=
    run.common rd' le_rfl (by omega) (by simp only [List.length_append];omega) le_rfl
  have uz : u=z := by
    by_contra ne
    have o := Geometry.overlap cu cz ne agree
    have o' := Geometry.overlap cz cu (Ne.symm ne) agree.symm
    omega
  subst z
  have := run.contains rd' (by simp only [List.length_append];omega) (by omega)
  omega



namespace Protect
open Square (Span Bar)
section
variable {q : ℕ} {I : Span}
theorem retainSoft31 {F : Roots (Fin m × Bool)} (bar : Bar F X q I) (st : I.start = P.length)
    (pre : P++Z <+: X) (keep : P++Z <+: A) (wide : 31*q ≤ Z.length)
    (last : P.length+Z.length ≤ I.stop) :
    ∃ J, Bar F A q J ∧ 31*q ≤ J.width ∧ J.start = P.length := by
  have same : SamePrefix X A (P++Z).length := by
    obtain ⟨D,e⟩ := pre
    obtain ⟨E,h⟩ := keep
    intro i hi
    rw [← e,← h,List.getElem?_append_left hi,List.getElem?_append_left hi]
  have can := keep.length_le
  obtain ⟨_,x,cx,px,r⟩ := bar
  rw [st] at r
  have rd := (r.restrict (a:=P.length) (b:=P.length+Z.length) le_rfl (by omega)
    last).copy same (by simp) can
  obtain ⟨e,le,z⟩ := extend_right rd (by
    intro t a
    rw [←same t (by rw [List.length_append];omega)]
    exact r.left t a)
  refine ⟨⟨P.length,e-P.length⟩,Bar.of_long ?_ cx px ?_,?_,rfl⟩
  · change 11*q ≤ e-P.length;omega
  · change Run A x P.length (P.length + (e-P.length))
    rw [Nat.add_sub_of_le (by omega)]
    exact z
  · change 31*q ≤ e-P.length;omega


end

end Protect

theorem ArmReader.inside_tail (reader : ArmReader T one X U)
    (fit : Fits (nextRoots T one).set 20 D) (fit' : Fits (nextRoots T one).set 20 A)
    (cut : U++D++K++A <+: X) (len : P.length ≤ (U++D++K++A).length) (earlyP : U.length ≤ P.length)
    (fixed : P++x <+: X)
    (mx : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (root : Selection.Root T k a) (pw : FracPower a (x++E++y)) (wide : 31*a.length ≤ x.length) :
    ∃ x B, (nextRoots T one).family.current x ∧ U++D = B++[x.letter 0] ∧
      2*x.p < K.length ∧ ∀ t, t < min K.length (11*x.p) → K[t]? = some (x.letter (1+t)) := by
  obtain ⟨z,i,j,cz,r,early,first,guarded,big⟩ := reader
  have last := reader_end cz r (early.trans_le earlyP) fixed mx root pw (by omega)
  have enough : U.length + 33*z.p ≤ j ∨ i+42*z.p < P.length := by
    rcases guarded with long|block
    · exact .inl (by omega)
    obtain ⟨u,cu,pu,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) one rfl)
      mx ((at_root (D:=withRoots T) rfl one).mpr root) pw
    have bar : Square.Bar (nextRoots T one) (P++(x++E++y)++Q) a.length ⟨P.length,(x++E++y).length⟩ :=
      Square.Bar.of_long (by dsimp;simp only [List.length_append];omega) cu pu run
    have pre : P++x <+: P++(x++E++y)++Q := ⟨E++y++Q,by simp only [List.append_assoc]⟩
    obtain ⟨I,guard,high,start⟩ := Protect.retainSoft31 bar rfl pre fixed wide (by simp only [Square.Span.stop,List.length_append];omega)
    rcases block.approach cz r guard high (by omega) with w|⟨w,_⟩
    · exact .inl (by omega)
    exact .inr (by omega)
  obtain ⟨R,cut⟩ := cut
  rw [←cut, List.append_assoc _ A] at r
  have left := inside fit cz
    (show Reads (U++D++(K++(A++R))) z i j from by rwa [←List.append_assoc (U++D) K])
  have right := inside fit' cz
    (show Reads (U++D++K++A++R) z i j from by rw [List.append_assoc _ A];exact r)
  rw [List.append_assoc (U++D) K] at r
  simp only [List.length_append] at len right
  have pos := z.pos
  have bound : (U++D).length+11*z.p < j := by rw [List.length_append];omega
  have st : i < (U++D).length := by rw [List.length_append];omega
  obtain ⟨x,cx,px,al⟩ := (nextRoots T one).translate cz ((U++D).length-1) 0
  simp only [Nat.zero_add] at al
  have last : ∃ B, U++D=B++[x.letter 0] := by
    have f := r.at_pos ((U++D).length-1) (by omega) (by omega)
    rw [List.getElem?_append_left (by omega),← Nat.add_zero ((U++D).length-1),←al] at f
    rw [Nat.add_zero] at f
    rcases List.eq_nil_or_concat (U++D) with e|⟨B,b,e⟩
    · rw [e,List.length_nil] at st;omega
    · rw [e,List.concat_eq_append] at f ⊢
      simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel,
        List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,
        Option.some.injEq] at f
      exact ⟨B,by rw [f]⟩
  obtain ⟨B,eq⟩ := last
  refine ⟨x,B,cx,eq,by omega,?_⟩
  intro t lt
  have f := r.at_pos ((U++D).length+t) (by omega) (by omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left (by omega)] at f
  rw [al,show (U++D).length-1+(1+t)=(U++D).length+t by omega]
  exact f


theorem common_impossible {u v : Line (Fin m × Bool)} {J H : Wd m}
    (cu : (nextRoots T one).family.current u) (cv : (nextRoots T one).family.current v)
    (ea : U++A=J++[u.letter 0]) (eb : V++B=H++[v.letter 0])
    (ul : 2*u.p < K.length) (vl : 2*v.p < K.length)
    (f : ∀ t, t < min K.length (11*u.p) → K[t]? = some (u.letter (1+t)))
    (g : ∀ t, t < min K.length (11*v.p) → K[t]? = some (v.letter (1+t)))
    (red : FreeGroup.reduce ((U++A)++invRev (V++B)) = (U++A)++invRev (V++B)) : False := by
  have same : Match u v 1 (min K.length (min (11*u.p) (11*v.p))) := by
    intro t low hi
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le low
    exact Option.some.inj ((f r (by omega)).symm.trans (g r (by omega)))
  have eq : u=v := by
    by_contra ne
    have a := Geometry.overlap cu cv ne same
    have b := Geometry.overlap cv cu (Ne.symm ne) same.symm
    omega
  subst v
  rw [ea,eb,FreeGroup.invRev_append] at red
  have drop : FreeGroup.reduce ((J++[u.letter 0])++(invRev [u.letter 0]++invRev H)) =
      FreeGroup.reduce (J++invRev H) := by
    apply FreeGroup.reduce.sound
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  have small : (FreeGroup.reduce (J++invRev H)).length ≤ (J++invRev H).length :=
    FreeGroup.reduce.red.length_le
  rw [drop] at red
  rw [red] at small
  simp only [List.length_append,FreeGroup.invRev_length,List.length_singleton] at small
  omega


end Burnside253.Paths.Track
end

-- Burnside253/SideGridReadersLoss
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

theorem fit_inv20 (f : Fits (nextRoots T one).set 20 A) :
    Fits (nextRoots T one).set 20 (invRev A) := by
  intro b hb R sub fr
  have hh := f _ (hb.inverse le_rfl) _ (infix_invRev sub) (fracPower_invRev fr)
  simpa only [FreeGroup.invRev_length,FreeGroup.invRev_invRev] using hh

theorem ArmReader.absorb_joint {H B' Y : Wd m}
    (l : ArmReader T one X U) (r : ArmReader T one (invRev Z) (invRev V))
    (px : P++x <+: X) (yq : y++Q <:+ Z)
    (rt : Selection.Root T k a)
    (pw : FracPower a (x++E++y))
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (small : x.length+E.length+10*a.length ≤ n*a.length)
    (lo : 31*a.length ≤ x.length) (hi : 31*a.length ≤ y.length)
    (qv : Q=D++V) (yd : Y=[] ∨ D=[])
    (loss : SoftLoss T P (x++E++y) Q a U H B' (Y++V)) :
    False := by
  obtain ⟨d₁,d₂,d₃,e₁,e₂,e,t,td,te,pe,cut,opt,joint⟩ := loss
  have a1 := grid_fit (one:=one) (A:=d₁) ⟨_,_,_,td,.inl rfl⟩
  have a3 := grid_fit (one:=one) (A:=d₃) ⟨_,_,_,td,.inr (.inr rfl)⟩
  have b1 := grid_fit (one:=one) (A:=e₁) ⟨_,_,_,te,.inl rfl⟩
  have b2 := grid_fit (one:=one) (A:=e₂) ⟨_,_,_,te,.inr (.inl rfl)⟩
  have easy (part : e <+: e₁) : False :=
    l.blocked px (by rw [pe,List.append_assoc])
      (((b1.infix part.isInfix).append a1).mono (by decide)) occ rt pw (by omega)
  rcases joint with ⟨p,_⟩|⟨s,K',su,sl,j,kq,red,_⟩
  · exact easy ((List.prefix_append _ _).trans p)
  rcases List.append_eq_append_iff.mp j with ⟨J,ej,_⟩|⟨K,ek,kt⟩
  · exact easy ⟨J,ej.symm⟩
  rcases opt with rfl|nil
  swap
  · exact easy (by rw [nil];exact List.nil_prefix)
  rcases yd with rfl|nil
  swap
  · exact r.blocked_right yq qv (by rw [nil];exact grid_empty) occ rt pw (by omega)
  simp only [List.append_nil,List.nil_append] at red cut kq
  rw [ek,←List.append_assoc] at pe
  rw [kt,←cut] at red kq
  obtain ⟨u,J,cu,ea,ul,f⟩ := l.inside_tail b1 a1
    (by rw [←pe];exact (List.prefix_append _ _).trans px)
    (by rw [pe]) (by rw [pe];simp) px occ rt pw lo
  have size : s.length < y.length := by
    rw [List.length_append,List.length_append] at sl;omega
  have sy : s <:+ y := List.suffix_of_suffix_length_le su (List.suffix_append _ _) (by omega)
  have q : invRev Q++invRev y <+: invRev Z := by
    obtain ⟨R,eq⟩ := yq
    exact ⟨invRev R,by rw [←eq,FreeGroup.invRev_append,FreeGroup.invRev_append]⟩
  have part : invRev Q++invRev s <+: invRev Z := by
    obtain ⟨R,eq⟩ := sy
    refine List.IsPrefix.trans ?_ q
    exact ⟨invRev R,by rw [←eq,FreeGroup.invRev_append,List.append_assoc]⟩
  have align : invRev V++invRev e₂++K++d₃ = invRev Q++invRev s := by
    rw [←show invRev (s++Q) = invRev Q++invRev s from FreeGroup.invRev_append,kq]
    simp only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
  have rev := reverse_occ one rfl occ
  have fv := fracPower_invRev pw
  rw [FreeGroup.invRev_append,FreeGroup.invRev_append,← List.append_assoc] at rev fv
  obtain ⟨v,H,cv,eb,vl,g⟩ := r.inside_tail (fit_inv20 b2) a3
    (by rw [align];exact part)
    (by rw [align,List.length_append];omega)
    (by rw [qv,FreeGroup.invRev_length,FreeGroup.invRev_length,List.length_append];omega)
    q rev (rt.inverse le_rfl) fv (by simp only [FreeGroup.invRev_length];omega)
  refine common_impossible cu cv ea eb ul vl f g ?_
  rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,FreeGroup.invRev_invRev]
  refine Eq.trans ?_ red
  apply FreeGroup.reduce.sound
  rw [kq]
  simp only [← FreeGroup.mul_mk,← FreeGroup.inv_mk]
  group

end Burnside253.Paths.Track
end

-- Burnside253/SideGridReadersAll
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The alternatives for simultaneous readers. Only the last (nonempty
fourth) shape can still give a reader when a fractional part survives. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

theorem SoftParts.cost (parts : SoftParts T P W Q a U M V) (rt : Selection.Root T k a)
    (narrow : GridNarrow T M) : n*a.length ≤ W.length+51*a.length := by
  rcases parts with ⟨_,_,eq,_⟩ | ⟨_,_,_,_,G,_,_,_,_,_,eq,head⟩ | ⟨_,_,_,_,_,_,_,_,size,_⟩
  · rw [eq,List.length_append,length_flatten_replicate];omega
  · rcases head with ⟨fr,cost⟩|⟨_,cost⟩
    · have len := narrow _ (rt.inverse le_rfl) G
        (by rw [eq];exact List.infix_append_right.trans List.infix_append_left) fr
      rw [FreeGroup.invRev_length] at len;omega
    · omega
  · omega

def EmptyGuard (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (X Z U M V : Wd m) : Prop :=
  (¬ArmReader T one X U ∧ ¬ArmReader T one (invRev Z) (invRev V)) ∨
  (Sec72.Free (nextRoots T one).set 10 M ∧
    ¬(ArmReader T one X U ∧ ArmReader T one (invRev Z) (invRev V))) ∨
  (¬ArmReader T one (invRev Z) (invRev V) ∧
    ∃ J Y, M=J++Y ∧ Sec72.Free (nextRoots T one).set 10 J ∧ Y≠[] ∧ SoftFraction T Y)

theorem SoftShape.readers (h : SoftShape T one X Z U M V) (lb : 232 ≤ n)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (narrow : GridNarrow T M) : EmptyGuard T one X Z U M V := by
  rcases h with ⟨_,_,_,fm,fa,fb,l,r,red⟩ | ⟨P,x,E,y,Q,a,px,yq,mid,rt,fu,occ,parts⟩
  · exact .inr (.inl ⟨fm,fun ⟨x,z⟩ => x.no_initial z fa fb l r red⟩)
  have size := parts.cost rt narrow
  have fl := (TailChart.fixed_strip (by omega) left).2.infix px.isInfix
  have fr := (TailChart.fixed_strip (by omega) right).2.infix yq.isInfix
  have root : a ∈ roots (withRoots T) n := by
    rw [←nextRoots_eq T (withRoots T) one rfl];exact rt
  have l := fl a root x List.infix_append_right
    (Sec72.fracPower_infix fu (List.infix_append_left.trans List.infix_append_left))
  have m' := mid a root E (List.infix_refl _)
    (Sec72.fracPower_infix fu (List.infix_append_right.trans List.infix_append_left))
  have r := fr a root y List.infix_append_left (Sec72.fracPower_infix fu List.infix_append_right)
  rw [List.length_append,List.length_append] at size
  rw [Nat.add_mul] at l r
  have := Nat.mul_le_mul_right a.length lb
  have xl : 11*a.length ≤ x.length := by omega
  have yl : 11*a.length ≤ y.length := by omega
  have small : x.length+E.length+10*a.length ≤ n*a.length := by omega
  have blockL {D : Wd m} (eq : P=U++D) (fit : Fits (nextRoots T one).set 40 D) :
      ¬ArmReader T one X U := fun h => h.blocked px eq fit occ rt fu xl
  have blockR {D : Wd m} (eq : Q=D++V) (fit : Fits (nextRoots T one).set 40 D) :
      ¬ArmReader T one (invRev Z) (invRev V) := fun h => h.blocked_right yq eq fit occ rt fu yl
  rcases parts with ⟨rfl,rfl,_⟩|⟨_,d₁,_,_,_,_,e₂,_,_,cut,_⟩|
    ⟨H,E₃,Y,D,eq,sy,qv,yd,sizeL,loss⟩
  · exact .inl ⟨blockL (D:=[]) (by simp) grid_empty,blockR (D:=[]) (by simp) grid_empty⟩
  · have a1 := grid_fit (one:=one) (A:=d₁) ⟨_,_,_,cut.triD,.inl rfl⟩
    have b2 := grid_fit (one:=one) (A:=e₂) ⟨_,_,_,cut.triE,.inr (.inl rfl)⟩
    exact .inl ⟨blockL cut.hL (a1.mono (by decide)),blockR cut.hR (b2.mono (by decide))⟩
  rw [List.length_append,List.length_append] at sizeL
  have joint : ¬(ArmReader T one X U ∧ ArmReader T one (invRev Z) (invRev V)) :=
    fun ⟨x,z⟩ => x.absorb_joint z px yq rt fu occ small (by omega) (by omega) qv yd loss
  obtain ⟨d₁,d₂,d₃,e₁,e₂,e,t,td,te,pe,cut,opt,node⟩ := loss
  have a1 := grid_fit (one:=one) (A:=d₁) ⟨_,_,_,td,.inl rfl⟩
  have a3 := grid_fit (one:=one) (A:=d₃) ⟨_,_,_,td,.inr (.inr rfl)⟩
  have b2 := grid_fit (one:=one) (A:=e₂) ⟨_,_,_,te,.inr (.inl rfl)⟩
  have b3 := soft_side (one:=one) (A:=E₃) ⟨_,_,_,te,.inr (.inr rfl)⟩
  rcases opt with rfl|rfl
  · rw [List.nil_append] at eq
    by_cases nil : Y=[]
    · rw [nil,List.append_nil] at eq
      exact .inr (.inl ⟨eq.symm ▸ b3,joint⟩)
    have clean := yd.resolve_left nil
    exact .inr (.inr ⟨blockR qv (by rw [clean];exact grid_empty),E₃,Y,eq,b3,nil,
      .inr ⟨_,rt,Sec72.fracPower_infix fu sy.isInfix⟩⟩)
  rw [List.append_nil] at pe
  refine .inl ⟨blockL pe (a1.mono (by decide)),?_⟩
  rcases yd with rfl|rfl
  swap
  · exact blockR qv grid_empty
  simp only [List.nil_append] at node
  rcases node with ⟨_,eq'⟩|⟨s,K,_,_,j,kq,_⟩
  · exact blockR eq' (b2.mono (by decide))
  have sub : K <:+ d₃ := by rw [cut,j,←List.append_assoc];exact List.suffix_append _ _
  have p : D <:+ invRev K++e₂ := by
    rw [qv,←List.append_assoc] at kq
    exact ⟨s,List.append_cancel_right kq⟩
  exact blockR qv ((((fit_inv20 (a3.infix sub.isInfix)).append b2).infix p.isInfix).mono (by decide))

theorem SoftShape.no_joint (h : SoftShape T one X Z U M V) (lb : 232 ≤ n)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (narrow : GridNarrow T M) (l : ArmReader T one X U)
    (r : ArmReader T one (invRev Z) (invRev V)) : False := by
  rcases h.readers lb left right narrow with p|p|p
  · exact p.1 l
  · exact p.2 ⟨l,r⟩
  · exact p.1 r

end Burnside253.Paths.Track
end

-- Burnside253/SoftProtectBlock
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! A second blocker in the absorption case. If the suffix Y survives,
the predecessor of the reversed seam is present on both sides of the
free reduction. A reading through K cannot recover that letter. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {j : ℕ} {K J H : Wd m} {z : Line (Fin m × Bool)}
namespace Protect

theorem reader_before_end {z : Line (Fin m × Bool)} {j : ℕ}
    (cz : (nextRoots T one).family.current z) (r : Reads X z i j) (early : i < P.length)
    (fixed : P++x <+: X)
    (mx : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (root : Selection.Root T k a) (pw : FracPower a (x++E++y))
    (wide : 11*a.length ≤ x.length) : j < P.length+x.length := by
  obtain ⟨R,e⟩ := fixed
  have pos := z.pos
  by_contra! beyond
  obtain ⟨u,cu,pu,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) one rfl)
    mx ((at_root (D:=withRoots T) rfl one).mpr root) pw
  have same : SamePrefix X (P++(x++E++y)++Q) (P.length+x.length) := by
    intro t lt
    have b : t < (P++x).length := by rwa [List.length_append]
    have e' : P++(x++E++y)++Q = (P++x)++(E++y++Q) := by simp only [List.append_assoc]
    rw [← e,e',List.getElem?_append_left b,List.getElem?_append_left b]
  have p0 := u.pos
  have rd' := (r.restrict (a:=i) (b:=min j (P.length+x.length))
    le_rfl (by omega) (by omega)).copy same (by omega) (by simp only [List.length_append];omega)
  have agree : Match u z P.length (min j (P.length+x.length) - P.length) :=
    run.common rd' le_rfl (by omega) (by simp only [List.length_append];omega) le_rfl
  have uz : u=z := by
    by_contra ne
    have o := Geometry.overlap cu cz ne agree
    have o' := Geometry.overlap cz cu (Ne.symm ne) agree.symm
    omega
  subst z
  have := run.contains rd' (by simp only [List.length_append];omega) (by omega)
  omega





theorem last_ne {b c : Fin m × Bool}
    (red : FreeGroup.reduce (((J++[b])++invRev (H++[c]))++V) =
      ((J++[b])++invRev (H++[c]))++V) : b ≠ c := by
  rintro rfl
  have drop : FreeGroup.reduce (((J++[b])++invRev (H++[b]))++V) =
      FreeGroup.reduce ((J++invRev H)++V) := by
    apply FreeGroup.reduce.sound
    simp only [←FreeGroup.mul_mk,←FreeGroup.inv_mk]
    group
  have l : (FreeGroup.reduce ((J++invRev H)++V)).length ≤ ((J++invRev H)++V).length :=
    FreeGroup.reduce.red.length_le
  rw [←drop,red] at l
  simp only [List.length_append,List.length_singleton,FreeGroup.invRev_length] at l
  omega

theorem block {b c : Fin m × Bool}
    (ne : b ≠ c) (rt : Selection.Root T k a)
    (pw : FracPower a ([c]++K))
    (cz : (nextRoots T one).family.current z)
    (rd : Reads (J++[b]++K++R) z i j)
    (early : i ≤ J.length) (wide : J.length+1+11*z.p ≤ j) :
    K.length < 11*z.p := by
  by_contra! large
  obtain ⟨x,cx,px,align⟩ := (nextRoots T one).translate cz J.length 0
  obtain ⟨v,copy⟩ := (frac_iff rt.prim [] ([c]++K) []).mp pw
  let y := lineOf a rt.prim v
  have cy : (nextRoots T one).family.current y := ⟨a,rt,v,rfl⟩
  have orig (t : ℕ) (ht : t < 1+11*z.p) :
      ([b]++K)[t]? = some (x.letter t) := by
    have f := rd.at_pos (J.length+t) (by omega) (by omega)
    rw [List.append_assoc J [b] K,at_middle J ([b]++K) R
      (by rw [List.length_append,List.length_singleton];omega)] at f
    simpa only [Nat.zero_add] using f.trans (congrArg some (align t).symm)
  have ref (t : ℕ) (ht : t < 1+11*z.p) :
      ([c]++K)[t]? = some (y.letter t) := by
    simpa only [List.nil_append,List.append_nil] using
      copy.at_pos t (by simp) (by simp only [List.length_nil,List.length_append,List.length_singleton];omega)
  have common : Match x y 1 (11*z.p) := by
    intro t low hi
    apply Option.some.inj
    rw [←orig _ hi,←ref _ hi,List.getElem?_append_right (by simpa using low),
      List.getElem?_append_right (by simpa using low)]
    rfl
  have eq : x=y := by
    by_contra bad
    have := (Geometry.overlap cx cy bad common).1
    omega
  have f := orig 0 (by omega)
  rw [eq,←ref _ (by omega)] at f
  exact ne (by simpa using f)

theorem short_reversed
    (rt : Selection.Root T k a)
    (pw : FracPower a (invRev B++K))
    (red : FreeGroup.reduce ((L++B)++V) = (L++B)++V)
    (nonempty : B ≠ [])
    (cz : (nextRoots T one).family.current z)
    (rd : Reads (L++K++R) z i j)
    (early : i < L.length) (wide : L.length+11*z.p ≤ j) :
    K.length < 11*z.p := by
  rcases List.eq_nil_or_concat L with e|⟨J,b,e⟩
  · rw [e,List.length_nil] at early;omega
  rw [e,List.concat_eq_append] at red rd early wide
  rw [List.length_append,List.length_singleton] at early wide
  rcases List.eq_nil_or_concat (invRev B) with f|⟨H,c,f⟩
  · have := congrArg invRev f
    rw [FreeGroup.invRev_invRev] at this
    exact False.elim (nonempty this)
  rw [List.concat_eq_append] at f
  rw [f, List.append_assoc] at pw
  have e' : B = invRev (H++[c]) := by rw [←f,FreeGroup.invRev_invRev]
  rw [e'] at red
  apply block (last_ne red) rt _ cz rd (by omega) wide
  exact Sec72.fracPower_infix pw List.infix_append_right

end Protect
end Burnside253.Paths.Track
end

-- Burnside253/SoftProtectReverse
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Both contacts contain at least two periods. Their total length
ensures that one contains six periods for the canonical splice. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {K J H Y S : Wd m}

namespace Protect
open Square (Span Bar)
/-- The two words disagree at the letter before K. This witnesses
that the two periodic lines giving the overlap are distinct. -/
private theorem reversed_match {z : Line (Fin m × Bool)} {j : ℕ}
    (rt : Selection.Root T k a)
    (pw : FracPower a (invRev B++K))
    (red : FreeGroup.reduce ((L++B)++V) = (L++B)++V)
    (nonempty : B ≠ [])
    (rd : Reads (L++K++R) z i j) (early : i < L.length)
    (wide : L.length+K.length ≤ j) :
    ∃ y, (nextRoots T one).family.current y ∧ z ≠ y ∧ Match z y L.length K.length := by
  rcases List.eq_nil_or_concat L with e|⟨J,b,e⟩
  · rw [e,List.length_nil] at early;omega
  rw [e,List.concat_eq_append] at red rd early wide ⊢
  rw [List.length_append,List.length_singleton] at early wide ⊢
  rcases List.eq_nil_or_concat (invRev B) with f|⟨H,c,f⟩
  · have := congrArg invRev f
    rw [FreeGroup.invRev_invRev] at this
    exact False.elim (nonempty this)
  rw [List.concat_eq_append] at f
  rw [f,List.append_assoc] at pw
  have e' : B = invRev (H++[c]) := by rw [←f,FreeGroup.invRev_invRev]
  rw [e'] at red
  have no := last_ne red
  obtain ⟨v,copy⟩ := (frac_iff rt.prim J ([c]++K) R).mp
    (Sec72.fracPower_infix pw List.infix_append_right)
  let y := lineOf a rt.prim v
  have cy : (nextRoots T one).family.current y := ⟨a,rt,v,rfl⟩
  rw [List.append_assoc J [b] K] at rd
  have old (t : ℕ) (lt : t < 1+K.length) : ([b]++K)[t]? = some (z.letter (J.length+t)) := by
    have q := rd.at_pos (J.length+t) (by omega) (by omega)
    rw [at_middle J ([b]++K) R (by rw [List.length_append,List.length_singleton];omega)] at q
    exact q
  have new (t : ℕ) (lt : t < 1+K.length) : ([c]++K)[t]? = some (y.letter (J.length+t)) := by
    have q := copy.at_pos (J.length+t) (by omega)
      (by simp only [List.length_append,List.length_singleton];omega)
    rw [at_middle J ([c]++K) R (by rw [List.length_append,List.length_singleton];omega)] at q
    exact q
  refine ⟨y,cy,?_,?_⟩
  · intro eq
    have q := old 0 (by omega)
    rw [eq,←new 0 (by omega)] at q
    exact no (by simpa using q)
  · intro t lo hi
    apply Option.some.inj
    rw [show t = J.length+(t-J.length) by omega,←old (t-J.length) (by omega),←new (t-J.length) (by omega),
      List.getElem?_append_right (by rw [List.length_singleton];omega),List.getElem?_append_right (by rw [List.length_singleton];omega)]
    rfl

set_option maxHeartbeats 900000 in
theorem no_reversed_reader
    (reader : ArmReader T one X U)
    (fixed : P++x <+: X)
    (pe : P=U++A++K++D)
    (first : Fits (nextRoots T one).set 20 A)
    (last : Fits (nextRoots T one).set 20 D)
    (red : FreeGroup.reduce ((U++A++B)++V) = (U++A++B)++V)
    (nonempty : B ≠ [])
    (rev : FracPower (invRev a) (invRev B++K))
    (mx : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (root : Selection.Root T k a) (pw : FracPower a (x++E++y))
    (wide : 11*a.length ≤ x.length) (full : 31*a.length ≤ x.length)
    (blocker : ∀ b S, Selection.Root T k b → FracPower b K → FracPower b S →
        2*b.length ≤ K.length → 2*b.length ≤ S.length →
        (6*b.length ≤ K.length ∨ 6*b.length ≤ S.length) → S.length ≤ 11*a.length →
        S <+: x++E++y → False) : False := by
  obtain ⟨z,i,j,cz,r,early,cheap,protect,big⟩ := reader
  have plen := congrArg List.length pe
  simp only [List.length_append] at plen
  have left := reader_end cz r (by omega) fixed mx root pw wide
  have inx := reader_before_end cz r (by omega) fixed mx root pw wide
  have enough : U.length + 33*z.p ≤ j ∨ i+42*z.p < P.length ∧
      ∀ y s u, (nextRoots T one).family.current y → z ≠ y → Match z y s u →
        s ≤ i+22*z.p → s+u+10*z.p < P.length := by
    rcases protect with long|block
    · exact .inl (by omega)
    obtain ⟨u,cu,pu,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) one rfl)
      mx ((at_root (D:=withRoots T) rfl one).mpr root) pw
    have bar : Square.Bar (nextRoots T one) (P++(x++E++y)++Q) a.length ⟨P.length,(x++E++y).length⟩ :=
      Bar.of_long (by dsimp;simp only [List.length_append];omega) cu pu run
    have pre : P++x <+: P++(x++E++y)++Q := ⟨E++y++Q,by simp only [List.append_assoc]⟩
    obtain ⟨I,guard,high,start⟩ := retainSoft31 bar rfl pre fixed full (by simp only [Square.Span.stop,List.length_append];omega)
    rcases block.approach cz r guard high (by omega) with w|w
    · exact .inl (by omega)
    rw [start] at w
    exact .inr w
  have small : j < P.length + 11*a.length := by
    let d := 11*a.length
    have cat : (x.take d)++(x.drop d++E)++y=x++E++y := by rw [← List.append_assoc,List.take_append_drop]
    have pref : P++x.take d <+: X :=
      (show P++x.take d <+: P++x from ⟨x.drop d,by rw [List.append_assoc,List.take_append_drop]⟩).trans fixed
    have len : (x.take d).length = 11*a.length := by rw [List.length_take];unfold d;omega
    have := reader_before_end (E:=x.drop d++E) (y:=y) cz r (by omega) pref
      (by rw [cat];exact mx) root (by rw [cat];exact pw) len.ge
    omega
  obtain ⟨R,e⟩ := fixed
  have rd : Reads (U++A++K++(D++x++R)) z i j := by
    rw [←e,pe] at r
    simpa only [List.append_assoc] using r
  have s := inside (P:=U) (Q:=K++(D++x++R)) first cz
    (show Reads (U++A++(K++(D++x++R))) z i j from by
      simpa only [List.append_assoc] using rd)
  have d := inside (P:=U++A++K) (Q:=x++R) last cz
    (show Reads (U++A++K++D++(x++R)) z i j from by
      simpa only [List.append_assoc] using rd)
  simp only [List.length_append] at d
  have p := z.pos
  have short := short_reversed (root.inverse le_rfl) rev red nonempty cz rd
    (by rw [List.length_append];omega) (by rw [List.length_append];omega)
  have strict : U.length+33*z.p ≤ j := by
    rcases enough with ok|⟨late,block⟩
    · exact ok
    obtain ⟨y,cy,ne,agree⟩ := reversed_match (one:=one) (root.inverse le_rfl) rev red nonempty
      rd (by rw [List.length_append];omega) (by rw [List.length_append];omega)
    have := block y (U++A).length K.length cy ne agree (by rw [List.length_append];omega)
    rw [List.length_append] at this
    rcases protect with big'|big'|res
    · omega
    · omega
    obtain ⟨t,cost⟩ := res z cz rfl r
    have edge := cost.inner y (U++A).length K.length cy ne agree
      (by rw [List.length_append];omega)
    rw [List.length_append] at edge
    have near := cost.near
    omega
  have sum : P.length + 12*z.p ≤ j + K.length := by omega
  have long : 2*z.p ≤ K.length := by omega
  have out : P.length+2*z.p ≤ j := by omega
  have reached : (U++A).length+K.length ≤ j := by rw [List.length_append];omega
  obtain ⟨b,hb,t,rfl⟩ := cz
  change 2*b.length ≤ K.length at long
  change P.length + 12*b.length ≤ j + K.length at sum
  change P.length+2*b.length ≤ j at out
  have kr : FracPower b K :=
    (frac_iff ((nextRoots T one).primitive _ hb) (U++A) K (D++x++R)).mpr
      ⟨t,rd.restrict (by rw [List.length_append];omega) (by omega) reached⟩
  let S := x.take (j-P.length)
  have len : S.length = j-P.length := by unfold S;rw [List.length_take];omega
  have xr : FracPower b S := by
    have f : Reads (P++S++(x.drop (j-P.length)++R))
        (lineOf b ((nextRoots T one).primitive _ hb) t) i j := by
      rw [←e] at r
      unfold S
      simpa only [List.append_assoc,←List.append_assoc (x.take (j-P.length)),
        List.take_append_drop] using r
    exact (frac_iff ((nextRoots T one).primitive _ hb) P S _).mpr
      ⟨t,f.restrict (by omega) (by omega) (by omega)⟩
  exact blocker b S hb kr xr long (by omega) (by omega) (by omega)
    ((List.take_prefix _ x).trans ((List.prefix_append _ E).trans (List.prefix_append _ y)))

end Protect
end Burnside253.Paths.Track
end

-- Burnside253/SoftProtectLoss
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Readers in prepared products. For each kind of final turn, the
eleven-period prefix and suffix suffice. No visibility is used here. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {K H Y S : Wd m}

class FlipGuard (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop where
  splice : Splice6 T
  mix : Mix T

theorem SoftLoss.protected_ends [FlipGuard T] {E₃ : Wd m}
    (loss : SoftLoss T P (x++E++y) Q a U H E₃ (Y++V))
    (px : P++x <+: X) (yq : y++Q <:+ Z)
    (rt : Selection.Root T k a)
    (pw : FracPower a (x++E++y))
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (lo : 11*a.length ≤ x.length) (hi : 11*a.length ≤ y.length)
    (qv : Q=D++V) (yd : Y=[] ∨ D=[])
    (ne : H ≠ [] ∨ Y ≠ []) (full : 31*a.length ≤ x.length) :
    ¬ArmReader T one X U ∧ ¬ArmReader T one (invRev Z) (invRev V) := by
  obtain ⟨d₁,d₂,d₃,e₁,e₂,e,t,td,te,pe,cut,opt,node⟩ := loss
  have a1 := grid_fit (one:=one) (A:=d₁) ⟨_,_,_,td,.inl rfl⟩
  have a3 := grid_fit (one:=one) (A:=d₃) ⟨_,_,_,td,.inr (.inr rfl)⟩
  have b1 := grid_fit (one:=one) (A:=e₁) ⟨_,_,_,te,.inl rfl⟩
  have b2 := grid_fit (one:=one) (A:=e₂) ⟨_,_,_,te,.inr (.inl rfl)⟩
  have blockL {A : Wd m} (eq : P=U++A) (fit : Fits (nextRoots T one).set 40 A) :
      ¬ArmReader T one X U := fun h => h.blocked px eq fit occ rt pw lo
  have blockR {A : Wd m} (eq : Q=A++V) (fit : Fits (nextRoots T one).set 40 A) :
      ¬ArmReader T one (invRev Z) (invRev V) := fun h => h.blocked_right yq eq fit occ rt pw hi
  rcases ne with nh|ny
  · rw [opt.resolve_left nh,List.append_nil] at pe
    refine ⟨blockL pe (a1.mono (by decide)),?_⟩
    rcases yd with rfl|rfl
    swap
    · exact blockR qv grid_empty
    rw [opt.resolve_left nh] at node
    simp only [List.nil_append] at node
    rcases node with ⟨_,eq⟩|⟨s,K',_,_,j,kq,_⟩
    · exact blockR eq (b2.mono (by decide))
    have sub : K' <:+ d₃ := by rw [cut,j,←List.append_assoc];exact List.suffix_append _ _
    have p : D <:+ invRev K'++e₂ := by
      rw [qv,←List.append_assoc] at kq
      exact ⟨s,List.append_cancel_right kq⟩
    exact blockR qv ((((fit_inv20 (a3.infix sub.isInfix)).append b2).infix p.isInfix).mono (by decide))
  rw [yd.resolve_left ny,List.nil_append] at qv
  subst Q
  refine ⟨?_,blockR (A:=[]) (by simp) grid_empty⟩
  have easy (part : e <+: e₁) : ¬ArmReader T one X U :=
    blockL (by rw [pe,List.append_assoc]) (((b1.infix part.isInfix).append a1).mono (by decide))
  rcases opt with rfl|nil
  swap
  · exact easy (by rw [nil];exact List.nil_prefix)
  rcases node with ⟨p,_⟩|⟨s,K',su,_,j,kq,red,extra⟩
  · exact easy ((List.prefix_append _ _).trans p)
  rcases List.append_eq_append_iff.mp j with ⟨J,ej,_⟩|⟨K,ek,kt⟩
  · exact easy ⟨J,ej.symm⟩
  rw [ek,←List.append_assoc] at pe
  rw [kt] at red kq
  simp only [List.append_nil] at red
  have orig : FreeGroup.reduce ((U++e₁++(e₂++Y))++V) = (U++e₁++(e₂++Y))++V := by
    rw [List.append_assoc (U++e₁),List.append_assoc e₂ Y V]
    refine Eq.trans ?_ red
    apply FreeGroup.reduce.sound
    rw [kq]
    simp only [← FreeGroup.mul_mk,← FreeGroup.inv_mk]
    group
  have rev : FracPower (invRev a) (invRev (e₂++Y)++K) := by
    have sf := fracPower_invRev (Sec72.fracPower_infix pw su.isInfix)
    rw [←List.append_assoc _ Y V] at kq
    have eqs := List.append_cancel_right kq
    rw [eqs,List.append_assoc _ e₂ Y,FreeGroup.invRev_append,FreeGroup.invRev_invRev,
      ←List.append_assoc] at sf
    exact Sec72.fracPower_infix sf List.infix_append_left
  intro read
  refine Protect.no_reversed_reader read px pe b1 a1 orig
    (by intro h;exact ny (List.append_eq_nil_iff.mp h).2) rev occ rt pw lo full ?_
  intro b W hb fk fs lk ls large sa pref
  obtain ⟨v,Y₀,N,A₁,tr,hu,pre,can,hn⟩ := extra
  letI : Splice6 T := FlipGuard.splice
  refine reverse_source FlipGuard.mix hn hb rt fk fs lk ls large sa pref can pe tr pre ?_
  rw [hu]
  have eqt : d₃ = t := by simpa only [List.nil_append] using cut
  rw [eqt]
  rw [←List.append_assoc _ Y V] at kq
  have eqs := List.append_cancel_right kq
  rw [eqs]
  exact ⟨e₂++Y,by simp only [List.append_assoc]⟩

theorem SoftParts.protected_ends [FlipGuard T]
    (parts : SoftParts T P (x++E++y) Q a U M V)
    (px : P++x <+: X) (yq : y++Q <:+ Z)
    (rt : Selection.Root T k a)
    (pw : FracPower a (x++E++y))
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (lo : 11*a.length ≤ x.length) (hi : 11*a.length ≤ y.length)
    (nonfree : ¬Sec72.Free (nextRoots T one).set 10 M)
    (large : n*a.length < (x++E++y).length+20*a.length → 31*a.length ≤ x.length) :
    ¬ArmReader T one X U ∧ ¬ArmReader T one (invRev Z) (invRev V) := by
  have blockL {A : Wd m} (eq : P=U++A) (fit : Fits (nextRoots T one).set 40 A) :
      ¬ArmReader T one X U := fun h => h.blocked px eq fit occ rt pw lo
  have blockR {A : Wd m} (eq : Q=A++V) (fit : Fits (nextRoots T one).set 40 A) :
      ¬ArmReader T one (invRev Z) (invRev V) := fun h => h.blocked_right yq eq fit occ rt pw hi
  rcases parts with ⟨rfl,rfl,_⟩|⟨_,d₁,_,_,_,_,e₂,_,_,cut,_⟩|
    ⟨H,E₃,Y,D,eq,_,qv,yd,sz,loss⟩
  · exact ⟨blockL (A:=[]) (by simp) grid_empty,blockR (A:=[]) (by simp) grid_empty⟩
  · have a1 := grid_fit (one:=one) (A:=d₁) ⟨_,_,_,cut.triD,.inl rfl⟩
    have b2 := grid_fit (one:=one) (A:=e₂) ⟨_,_,_,cut.triE,.inr (.inl rfl)⟩
    exact ⟨blockL cut.hL (a1.mono (by decide)),blockR cut.hR (b2.mono (by decide))⟩
  refine loss.protected_ends px yq rt pw occ lo hi qv yd ?_ (large sz)
  by_contra! bad
  obtain ⟨_,_,_,_,_,_,_,_,te,_⟩ := loss
  apply nonfree
  rw [eq,bad.1,bad.2,List.nil_append,List.append_nil]
  exact soft_side ⟨_,_,_,te,.inr (.inr rfl)⟩

end Burnside253.Paths.Track
end

-- Burnside253/SoftProtectGate
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! At the end of a complete mark there is a tenfold separator,
in general in a different phase from its initial ten periods. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {c d π j : ℕ} {Y : Config m} {b : Wd m}

namespace Protect

theorem end_marker (mark : CyclicMark T one W a P Q i) :
    ∃ I, Marker T k I ∧ I <:+ P := by
  obtain ⟨b,hb,_,R,_,_,eq⟩ := mark.rev.phase_root
  have rt := (show Selection.Root T k b from hb).inverse le_rfl
  refine ⟨ten (invRev b),⟨_,rt.prim,rt.red,rt.fresh,rfl⟩,invRev R,?_⟩
  have rev := congrArg invRev eq
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_append,ten,S41.invRev_pow] at rev
  exact rev.symm

theorem end_gate (sl : GridSlice X Y.w c π d) (mark : CyclicMark T one W a P Q i)
    (eq : Y.w = F++ten W++G) (good : j < (mark.sheet F.length).size)
    (lo : c ≤ (mark.sheet F.length).lo j) (hi : (mark.sheet F.length).hi j ≤ d) :
    P <:+ X.take (π+((mark.sheet F.length).hi j-c)) := by
  have hd := sl.initial_part (mark.cells eq) (List.prefix_refl _) good lo hi
  have fit := sl.oldBound
  have width := (mark.cells eq).width
  unfold Grid.hi at hi ⊢
  let u := π+((mark.sheet F.length).lo j-c)
  have e : π+((mark.sheet F.length).lo j+(mark.sheet F.length).width-c) =
      u+P.length := by unfold u;omega
  rw [e,Transport.take_eq X (Nat.le_add_right u P.length) le_rfl,hd,Nat.add_sub_cancel_left,List.take_length]
  exact List.suffix_append _ _

theorem image_late {S R' : Wd m} (r : Ready T (withRoots T) L U R b S)
    (g : Corresponds T (withRoots T) L R S A B R')
    (sl : GridSlice X Y.w c π d) (mark : CyclicMark T one W a P Q i)
    (hw : Primitive W) (eq : Y.w = F++ten W++G) (hi : d ≤ F.length+10*W.length)
    (lo : c ≤ (mark.sheet F.length).lo j) (fin : (mark.sheet F.length).hi (j+1) ≤ d)
    (pre : X.take (π+((mark.sheet F.length).hi (j+1)-c)) <+: A++B) :
    π+((mark.sheet F.length).lo j-c) < A.length := by
  have pos := sl.oldBound
  have len := pre.length_le
  rw [List.length_take,List.length_append] at len
  obtain ⟨u,cu,_,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) one rfl)
    g.1 ((at_root (D:=withRoots T) rfl one).mpr (r.root.inverse le_rfl)) (r.cost rfl g).2.2.2
  let e := π+((mark.sheet F.length).hi (j+1)-c)
  have same : SamePrefix (A++B++R') X e := by
    obtain ⟨K,ke⟩ := pre
    intro t ht
    have b : t < (X.take e).length := by rw [List.length_take];unfold e at *;omega
    rw [←ke,List.append_assoc,List.getElem?_append_left b,List.getElem?_take_of_lt ht]
  by_contra! h
  have ord := next_cell (mark.sheet F.length) j
  unfold Grid.hi at ord
  have le : A.length ≤ e := by unfold e;unfold Grid.hi;omega
  exact sl.soft_blocked (j:=j) mark hw eq hi lo fin cu
    ((run.restrict (a:=A.length) (b:=e) le_rfl le
       (by unfold e;omega)).copy same le_rfl (by unfold e;omega)) h le_rfl


theorem initial_bound {S R' : Wd m} (r : Ready T (withRoots T) L U R b S)
    (g : Corresponds T (withRoots T) L R S A B R')
    (sl : GridSlice X Y.w c π d) (mark : CyclicMark T one W a P Q i)
    (hw : Primitive W) (eq : Y.w = F++ten W++G) (hi : d ≤ F.length+10*W.length)
    (lo : c ≤ (mark.sheet F.length).lo j) (fin : (mark.sheet F.length).hi (j+2) ≤ d)
    (pre : X.take (π+((mark.sheet F.length).hi (j+2)-c)) <+: A++B) :
    X.take (π+((mark.sheet F.length).hi j-c)) =
       A.take (π+((mark.sheet F.length).hi j-c)) ∧
       π+((mark.sheet F.length).hi j-c) ≤ A.length := by
  let H := mark.sheet F.length
  have next := next_cell H j
  have later := next_cell H (j+1)
  have ord : H.lo j ≤ H.hi j := Nat.le_add_right _ _
  have ord' : H.lo (j+1) ≤ H.hi (j+1) := Nat.le_add_right _ _
  have ord'' : H.lo (j+2) ≤ H.hi (j+2) := Nat.le_add_right _ _
  have chain : H.hi j ≤ H.hi (j+2) := next.trans (ord'.trans (later.trans ord''))
  have early := image_late (j:=j+1) r g sl mark hw eq hi ((lo.trans ord).trans next) fin pre
  have le : π+(H.hi j-c) ≤ A.length := (Nat.add_le_add_left (Nat.sub_le_sub_right next _) _).trans early.le
  refine ⟨?_,le⟩
  have fit := sl.oldBound
  change H.hi (j+2) ≤ d at fin
  change X.take (π+(H.hi (j+2)-c)) <+: A++B at pre
  obtain ⟨Z,pz⟩ := pre
  have slim : π+(H.hi j-c) ≤ (X.take (π+(H.hi (j+2)-c))).length := by
    rw [List.length_take];omega
  change X.take (π+(H.hi j-c)) = A.take (π+(H.hi j-c))
  rw [←List.take_append_of_le_length (l₂:=B) le,←pz,List.take_append_of_le_length slim,
    List.take_take,Nat.min_eq_left (by omega)]

end Protect
end Burnside253.Paths.Track
end

-- Burnside253/DonorReady
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! A common tail with different predecessors. Choose the phase right at
the start of the common tail, retaining its literal left extension in the
donor. The same extension is blocked in the receiving word. -/
namespace Burnside253.Paths.Track.Protect
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N M : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {L P Y A U R b c K S E : Wd m}

/-- The two halves of a fractional power are respectively a suffix
and prefix of a single phased power of the same selected root. -/
theorem donor_phase (hn : 1 ≤ n) (rt : Selection.Root T k b)
    (read : FracPower b (Y++K)) :
    ∃ c N, Selection.Root T k c ∧ c.length=b.length ∧
      Y <:+ (List.replicate N c).flatten ∧ K <+: (List.replicate N c).flatten := by
  obtain ⟨j,N,C,h⟩ := S44b.frac_prefix_rot rt.prim.length_pos read
  have rx := rt.rotate hn le_rfl j
  have eq : K++C++Y = (List.replicate N ((b.rotate j).rotate Y.length)).flatten := by
    rw [←L515.pow_rotate rx.prim.length_pos,←h,List.append_assoc Y K C,
      List.rotate_append_length_eq]
  refine ⟨_,N,rx.rotate hn le_rfl _,by simp only [List.length_rotate],
    ⟨_,eq⟩,⟨C++Y,?_⟩⟩
  rw [←List.append_assoc,eq]

/-- Two left extensions on the same phase have a common last letter
unless one is empty. A reduced junction excludes that common letter. -/
theorem donor_block (red : FreeGroup.reduce (P++invRev L) = P++invRev L)
    (endp : Y <:+ P) (live : 0 < Y.length)
    (prev : Y <:+ (List.replicate N c).flatten)
    (head : E <:+ L) (alt : E <:+ (List.replicate M c).flatten) : E = [] := by
  have first : Y <:+ (List.replicate (M+N) c).flatten :=
    prev.trans (by rw [flatten_replicate_add];exact List.suffix_append _ _)
  have second : E <:+ (List.replicate (M+N) c).flatten :=
    alt.trans (by rw [Nat.add_comm M,flatten_replicate_add];exact List.suffix_append _ _)
  have apart {W : Wd m} (hP : W <:+ P) (hL : W <:+ L) : W.length ≤ 0 := by
    apply S71d.cancel_bound (X:=[]) (B:=invRev L) (V:=invRev L)
      (by simp : P=P++[]) (by simp) (FreeGroup.IsReduced.of_reduce_eq red) hP
    rwa [FreeGroup.invRev_invRev]
  rcases le_total E.length Y.length with left|right
  · have sub := (List.suffix_of_suffix_length_le second first left).trans endp
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (apart sub head))
  have sub := (List.suffix_of_suffix_length_le first second right).trans head
  exact (Nat.not_le_of_gt live (apart endp sub)).elim

/-- Maximal extension, with both the original `K` and its left phase retained.
The quantitative argument uses only the old canonical word and the
doubled bound n+44 for readings in it. -/
theorem donor_extend (lb : 106 ≤ n) (fixed : Strip T (withRoots T) 44 A)
    (pre : L++K <+: A) (red : FreeGroup.reduce (P++invRev L) = P++invRev L)
    (rt : Selection.Root T k b) (read : FracPower b (Y++K))
    (wide : 11*b.length ≤ K.length) (cost : Y.length ≤ n*b.length)
    (endp : Y <:+ P) (live : 0 < Y.length) :
    ∃ U R c S, A=L++U++R ∧ Ready T (withRoots T) L U R c S ∧
      K <+: U ∧ 2*U.length ≤ (n+44)*c.length ∧
      invRev Y <+: invRev (List.replicate n c).flatten ∧ c.length=b.length := by
  have hn : 1 ≤ n := by omega
  obtain ⟨c,N,rc,per,prev,next⟩ := donor_phase hn rt read
  have fr : FracPower c K := ⟨N,next.isInfix⟩
  have fit := fixed.2
  rw [←nextRoots_eq T (withRoots T) hn rfl] at fit
  have size := fit c rc K (List.infix_append_right.trans pre.isInfix) fr
  have floor := Nat.mul_le_mul_right c.length lb
  have base : K <+: (List.replicate n c).flatten :=
    S44b.prefix_pow_comparable next (List.prefix_refl _)
      (by rw [length_flatten_replicate];rw [Nat.add_mul] at size;omega)
  obtain ⟨tail,ht⟩ := base
  obtain ⟨D,hd⟩ := pre
  have current := (at_root (D:=withRoots T) rfl hn).mpr rc
  obtain ⟨H,E,J,R,eh,ed,mx⟩ :=
    extend_occ ((setData T (withRoots T)).toTower.ctxS (k+1) 10) L K D ⟨c,current,fr⟩
  obtain ⟨a,ha,occ⟩ := mx.1
  obtain ⟨M,left,right,reach,_⟩ := Paths.align hn rc ((at_root (D:=withRoots T) rfl hn).mp ha)
    (L:=[]) (by simpa using ht : []++K++tail=(List.replicate n c).flatten)
    (by omega) occ
  rw [List.append_nil] at left
  have nil := donor_block red endp live prev (show E <:+ L from ⟨H,eh.symm⟩) left
  subst E
  rw [List.append_nil] at eh
  subst H
  rw [List.nil_append] at reach mx
  have word : A=L++(K++J)++R := by rw [←hd,ed];simp only [List.append_assoc]
  have len := fit c rc _ (by rw [word];exact List.infix_append_right.trans List.infix_append_left) reach
  obtain ⟨V,hv⟩ := right
  have pw : K++J <+: (List.replicate (n+M) c).flatten :=
    ⟨V,by rw [flatten_replicate_add,←ht,List.append_assoc,List.append_assoc,hv]⟩
  have lim := len
  rw [Nat.add_mul] at lim
  obtain ⟨S,hs⟩ := S44b.prefix_pow_comparable pw
    (List.prefix_refl (List.replicate n c).flatten) (by rw [length_flatten_replicate];omega)
  refine ⟨_,_,_,_,word,⟨by rw [←word];exact fixed.1,rc,mx,hs,by rw [List.length_append];omega,
    by omega⟩,List.prefix_append _ _,len,?_,per⟩
  have inv := prefix_invRev_of_suffix prev
  rw [S41.invRev_pow] at inv ⊢
  exact S44b.prefix_pow_comparable inv (List.prefix_refl _)
    (by rw [length_flatten_replicate,FreeGroup.invRev_length,FreeGroup.invRev_length,per];exact cost)

/-- The receiving arm of the common tail, with exact backward letters
for the complementary extension. No fixedness assumption on the donor
is needed once its reading and its predecessor are specified. -/
theorem donor_ready (lb : 146 ≤ n) (fixed : A ∈ Decided.fixedWords T)
    (pre : L++K <+: A) (red : FreeGroup.reduce (P++invRev L) = P++invRev L)
    (rt : Selection.Root T k b) (read : FracPower b (Y++K))
    (wide : 21*b.length ≤ K.length) (cost : Y.length ≤ 22*b.length)
    (endp : Y <:+ P) (live : 0 < Y.length) :
    ∃ U R c S, A=L++U++R ∧ Ready T (withRoots T) L U R c S ∧
      21*c.length ≤ U.length ∧ 2*U.length ≤ (n+44)*c.length ∧
      invRev Y <+: invRev (List.replicate n c).flatten ∧ c.length=b.length := by
  obtain ⟨U,R,c,S,word,h,pref,high,back,per⟩ :=
    donor_extend (by omega) (TailChart.fixed_strip lb fixed) pre red rt read
      (by omega) (cost.trans (Nat.mul_le_mul_right _ (by omega))) endp live
  exact ⟨U,R,c,S,word,h,by rw [per];exact wide.trans pref.length_le,high,back,per⟩

end Burnside253.Paths.Track.Protect
end
