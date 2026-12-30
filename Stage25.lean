module
public import CyclicBase
public import Stage12
public import Stage20
public import Stage22
public import Stage23
public import Stage24

@[expose] public section

-- Burnside253/NearHold
section
-- SPDX-License-Identifier: GPL-3.0-only








namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track
open Burnside253.Step (withRoots)
open Decided (fixedWords)
open Descending (Chain entry live)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ} {X Y Z a b P Q U V F G H K : Wd m}
    {A : Chain} {g : Cube T (withRoots T) hn N p O}

variable [Stable T] [Splice6 T]

theorem NewFree.fixed_rotation (ha : NewFree T a) (lb : 191 ≤ n)
    (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z) (j : ℕ) :
    NewFree T (a.rotate j) ∧ ∃ W ∈ fixedWords T, ten (a.rotate j) <:+: W := by
  obtain ⟨L,R,rfl⟩ := sub
  have longer := fixed_join227 (d:=11) lb ha fixed fixed (by decide)
  exact ⟨ha.rotate (by omega) j,_,longer,(rotation_infix a j 10).trans (List.infix_append L _ R)⟩

omit [Splice6 T] in
theorem held_mark (ha : NewFree T a) (lb : 191 ≤ n) (mix : Splice6 T)
    (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (mem : X ∈ fixedWords T) (ix : Index (nextRoots T hn) N p O) (h : Records g A)
    (front : ∀ d, Forward ix d)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (xo : F++(List.replicate 6 a).flatten <+: O.w)
    (xx : F++(List.replicate 6 a).flatten <+: X)
    (hb : Selection.Root T k b) (phase : a = ten b++H) (quiet : QuietPowers T a 37) :
    ReachesLeft (g.v (Incoming.solve A n)).w X (F++(List.replicate 3 a).flatten) := by
  obtain ⟨Q,q⟩ := xo
  obtain ⟨R,r⟩ := xx
  have alt : joinAt a 6 F R ∈ fixedWords T := by rw [joinAt,r];exact mem
  have pos := ha.1.length_pos
  let x := Incoming.solve A n
  by_cases turned : ∃ i, On N i ∧ x i = true
  swap
  · have same : g.v x = g.v zero := by
      apply g.agree
      intro j hj
      cases bit : x j
      · rfl
      exact (turned ⟨j,hj,bit⟩).elim
    exact ⟨_,by rw [show Incoming.solve A n=x from rfl,same,g.start];exact ⟨_,q⟩,⟨_,r⟩,
      by simp only [List.length_append,length_flatten_replicate];omega⟩
  obtain ⟨i,hi,bit,before⟩ := first_turn turned
  have st : F.length+4*a.length < (O.s i).start := by
    by_contra! early
    exact Bool.noConfusion ((h.quiet_six mix lb ix front ha fixed sub q.symm alt hi early tg quiet hb phase).symm.trans bit)
  have place : O.w = F++(List.replicate 3 a).flatten++ten b++(H++(List.replicate 2 a).flatten++Q) := by
    simp only [← q,phase,List.replicate_succ,List.flatten_cons,List.replicate_zero,List.flatten_nil,List.nil_append,List.append_assoc]
  have head : (F++(List.replicate 3 a).flatten++ten b).length ≤ (O.s i).start := by
    simp only [phase,List.length_append,length_flatten_replicate] at st ⊢;omega
  obtain ⟨W,u,v,wide⟩ := g.near_protect hi bit before place hb head
  have seen : F++(List.replicate 6 a).flatten <+: O.w := ⟨_,q⟩
  rcases le_total W.length (F++(List.replicate 6 a).flatten).length with short|long
  · exact ⟨W,v,(List.prefix_of_prefix_length_le u seen short).trans ⟨_,r⟩,by omega⟩
  exact ⟨_,(List.prefix_of_prefix_length_le seen u long).trans v,⟨_,r⟩,
    by simp only [List.length_append,length_flatten_replicate];omega⟩

theorem cyclic_place8 (hit : CycContains a (ten b)) :
    ∃ j, ∃ D H K : Wd m, a.rotate j = ten b++H ∧ (List.replicate 8 a).flatten = D++(List.replicate 6 (a.rotate j)).flatten++ten b++K := by
  obtain ⟨z,L,R,e⟩ := hit
  let t := z+L.length
  let C := a.take (t%a.length)
  let E := a.drop (t%a.length)
  have cut : C++E = a := List.take_append_drop ..
  have r : E++C = a.rotate t := (List.rotate_eq_drop_append_take_mod ..).symm
  have part : a.rotate t = ten b++(R++L) := by
    unfold t
    rw [← List.rotate_rotate,← e,List.append_assoc L (ten b) R,
      List.rotate_append_length_eq,List.append_assoc]
  refine ⟨t,C,R++L,(R++L)++E,part,?_⟩
  have rep : (List.replicate 8 a).flatten = C++(List.replicate 6 (E++C)).flatten++(E++C)++E := by
    rw [← cut]
    simp only [List.replicate_succ,List.flatten_cons,List.replicate_zero,List.flatten_nil,
      List.append_nil,List.append_assoc]
  rw [rep,r,part]
  simp only [List.append_assoc]

omit [Stable T] [Splice6 T] in
theorem place_eight {L : Wd m} (cut : P=L++U) (free : FreeMod n T.Rel 10 k U) (hn : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (occ : ten a <:+: Z) (eq : P = F++(List.replicate 8 a).flatten++G) :
    ∃ b j D H, Selection.Root T k b ∧ a.rotate j = ten b++H ∧
      F++D++(List.replicate 6 (a.rotate j)).flatten <+: L := by
  have pos : 1 ≤ n := by
    exact hn
  obtain ⟨b,hb,cy,_⟩ := ha.hidden_root pos old occ
  obtain ⟨j,D,H,K,start,place⟩ := cyclic_place8 cy
  let W := F++D++(List.replicate 6 (a.rotate j)).flatten
  have full : P = W++(ten b++(K++G)) := by
    simp only [eq,place,W,List.append_assoc]
  have len : W.length ≤ L.length := by
    by_contra! bad
    have s : ten b++(K++G) <:+ P := ⟨W,full.symm⟩
    have o : U <:+ P := ⟨L,cut.symm⟩
    have cmp := congrArg List.length (cut.symm.trans full)
    rw [List.length_append,List.length_append] at cmp
    have sub := List.suffix_of_suffix_length_le s o (by omega)
    exact free.2 b hb.prim (fun i _ hi => hb.fresh i hi)
      ((List.prefix_append _ _).isInfix.trans sub.isInfix)
  exact ⟨b,j,D,H,hb,start,List.prefix_of_prefix_length_le
    (show W <+: P from ⟨_,full.symm⟩) (show L <+: P from ⟨_,cut.symm⟩) len⟩



omit [Splice6 T] in
theorem held_flexible {L R I : Wd m}
    (lb : 191 ≤ n) (mix : Splice6 T) (ha : NewFree T a)
    (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (mem : P++I ∈ fixedWords T) (eq : P=F++(List.replicate 8 a).flatten++G)
    (cut : P=L++U) (free : FreeMod n T.Rel 10 k U)
    (quiet : QuietPowers T a 37) (odd : n%2=1) (sel : Selection.UpTo T k) (pos : 0 < k)
    (band : Flexible T (by omega) (L++R)) :
    ReachesLeft (Decided.rule227 lb T (L++R)) (P++I) (F++(List.replicate 3 a).flatten) := by
  have old := (TailChart.fixed_strip (by omega) fixed).1
  obtain ⟨b,j,D,H,hb,start,tail⟩ := place_eight cut free (by omega) ha old sub eq
  obtain ⟨fresh,W,hw,occ⟩ := ha.fixed_rotation lb fixed sub j
  obtain ⟨N,p,O,A,g,ix,e,h,tg,front⟩ := flex_front (by omega) band
  have comp := Computed.make g ix h tg
  have code := ((Decided.band227 lb odd sel pos).mp comp).2
  rw [e] at code
  rw [code]
  have xo := tail.trans (show L <+: O.w from ⟨_,e.symm⟩)
  have xx := tail.trans (show L <+: P++I from
    (show L <+: P from ⟨_,cut.symm⟩).trans (List.prefix_append _ _))
  obtain ⟨J,hJ,u,le⟩ := held_mark fresh lb mix hw occ mem ix h front tg xo xx hb start (quiet.rotate j)
  exact ⟨_,hJ,u,by simp only [List.length_append,length_flatten_replicate,List.length_rotate] at le ⊢;omega⟩

open FreeGroup (invRev)
variable {I J : Wd m}

omit [Splice6 T] in
theorem held_normal (lb : 191 ≤ n) (odd : n%2=1) (mix : Splice6 T)
    (sel : Selection.UpTo T k) (pos : 0 < k)
    (ha : NewFree T a) (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (fr : FracPower a K) (long : 8*a.length < K.length)
    (mem : F++K++G++I ∈ fixedWords T) (right : invRev I++J ∈ fixedWords T)
    (bound : ∀ c P Z, F++K++G=P++[c] → J=invRev [c]++Z → False)
    (quiet : QuietPowers T a 37)
    (band : Flexible T (by omega) (T.can k ((F++K++G++I)++(invRev I++J)))) :
    F++K.take (3*a.length+1) <+: Decided.rule227 lb T ((F++K++G++I)++(invRev I++J)) := by
  obtain ⟨j,hit⟩ := S44.rot_pow_prefix (k:=8) ha.1.length_pos fr long.le
  obtain ⟨C,hC⟩ := hit
  obtain ⟨fresh,W,hw,occ⟩ := ha.fixed_rotation lb fixed sub j
  have old := (Decided.fixed_spec227 lb odd sel pos).1
  obtain ⟨L,D₁,D₂,D₃,R,tri,cut,_,word⟩ := T.toTower.ih10_step le_rfl
    (old.ih2 mem) (old.ih2 right) bound
  rw [word, List.append_assoc L] at band
  have src : F++K++G = F++(List.replicate 8 (a.rotate j)).flatten++(C++G) := by
    rw [←hC];simp only [List.append_assoc]
  obtain ⟨A,u,v,w⟩ := held_flexible lb mix fresh hw occ mem src cut tri.1 (quiet.rotate j) odd sel pos band
  have ee (W : Wd m) : Decided.rule227 lb T W = Decided.rule227 lb T (T.can k W) := old.can_ext _
  rw [ee,word,List.append_assoc L]
  have left : F++K.take (3*a.length+1) <+: F++K++G++I := by
    have x : F++K.take (3*a.length+1) <+: F++K := ⟨K.drop (3*a.length+1),by rw [List.append_assoc,List.take_append_drop]⟩
    exact (x.trans (List.prefix_append _ _)).trans (List.prefix_append _ _)
  exact (List.prefix_of_prefix_length_le left v (by simp only [List.length_append,List.length_take,List.length_rotate,length_flatten_replicate] at w ⊢;omega)).trans u

#print axioms held_flexible
#print axioms held_normal
end Burnside253.Paths.Hub
end

-- Burnside253/NearBuffers
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! On each side of the old multiplication, the free piece can consume
less than two periods of the incoming text. Every periodic piece abutting
the retained end is therefore measured on that text. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {a b F X D Z L R U V c : Wd m}

theorem buffer_free (one : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (hit : ten a <:+: Z)
    (free : FreeMod n T.Rel 10 k D)
    (fr : FracPower a V) (sub : V <:+: D) : V.length < 2*a.length := by
  by_contra! long
  obtain ⟨b,hb,cy,_⟩ := ha.hidden_root one old hit
  obtain ⟨r,pre⟩ := S44.rot_pow_prefix ha.1.length_pos fr long
  rw [S41.pow_two] at pre
  obtain ⟨j,back⟩ := List.IsRotated.symm (show List.IsRotated a (a.rotate r) from ⟨r,rfl⟩)
  have mark : CycContains (a.rotate r) (ten b) :=
    cycContains_rotate (k:=j) (by rw [back];exact cy)
  exact free.2 b hb.prim (fun i _ hi => hb.fresh i hi)
    ((mark.infix_double.trans pre.isInfix).trans sub)

theorem buffer_left (one : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (hit : ten a <:+: Z)
    (quiet : QuietPowers T a d) (free : FreeMod n T.Rel 10 k D)
    (fr : FracPower a V) (long : 4*a.length ≤ V.length)
    (src : V <:+ L++D)
    (hc : c ∈ roots (withRoots T) n) (xs : X <:+ L) (run : FracPower c X) :
    X.length < d*c.length := by
  have dl : D.length < V.length := by
    by_contra! le
    have sub := List.suffix_of_suffix_length_le src (List.suffix_append _ _) le
    have := buffer_free one ha old hit free fr sub.isInfix
    omega
  obtain ⟨Y,eq⟩ := List.suffix_of_suffix_length_le (List.suffix_append L D) src dl.le
  rw [←eq] at fr src long
  have pre := Sec72.fracPower_infix fr List.infix_append_left
  have post := Sec72.fracPower_infix fr List.infix_append_right
  have size := buffer_free one ha old hit free post (List.infix_refl _)
  rw [List.length_append] at long
  obtain ⟨P,hP⟩ := src
  rw [←List.append_assoc] at hP
  have tail : Y <:+ L := ⟨P,List.append_cancel_right hP⟩
  rcases le_total X.length Y.length with le|le
  · exact quiet hc (Sec72.fracPower_infix pre
      (List.suffix_of_suffix_length_le xs tail le).isInfix) run
  have yr := Sec72.fracPower_infix run (List.suffix_of_suffix_length_le tail xs le).isInfix
  have := splice_overlap one (D:=withRoots T) rfl ha.1 ha.2.2 old hit hc pre yr
  omega

theorem buffer_right (one : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (hit : ten a <:+: Z)
    (quiet : QuietPowers T a d) (free : FreeMod n T.Rel 10 k D)
    (fr : FracPower (invRev a) V) (long : 4*a.length ≤ V.length)
    (src : V <+: D++R)
    (hc : c ∈ roots (withRoots T) n) (xs : X <+: R) (run : FracPower c X) :
    X.length < d*c.length := by
  have cf : Selection.Root T k c := (Selection.root_iff one).mp hc
  have hi : invRev c ∈ roots (withRoots T) n := (Selection.root_iff one).mpr (cf.inverse le_rfl)
  have fr' := fracPower_invRev fr
  rw [FreeGroup.invRev_invRev] at fr'
  obtain ⟨P,hP⟩ := src
  obtain ⟨Q,hQ⟩ := xs
  have sr : invRev V <:+ invRev R++invRev D := ⟨invRev P,by
    simpa only [FreeGroup.invRev_append] using congrArg invRev hP⟩
  have xr : invRev X <:+ invRev R := ⟨invRev Q,by
    simpa only [FreeGroup.invRev_append] using congrArg invRev hQ⟩
  have ans := buffer_left one ha old hit quiet (T.toTower.freeMod_invRev le_rfl free)
    fr' (by rwa [FreeGroup.invRev_length]) sr hi xr (fracPower_invRev run)
  rwa [FreeGroup.invRev_length,FreeGroup.invRev_length] at ans

#print axioms buffer_right
end Burnside253.Paths.WindowTurn
end

-- Burnside253/NearBand
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Decided (fixedWords)
variable {m n k d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {a b F X D Z L R U V c Y J K : Wd m}

theorem quiet_to37 (h : QuietPowers T a 36) : QuietPowers T a 37 := by
  intro b hb W fw gw
  have := h hb fw gw
  omega

private theorem middle_fit (lb : 191 ≤ n)
    (left : Fits (roots (withRoots T) n) (n+44) L)
    (right : Fits (roots (withRoots T) n) (n+44) R)
    (free : FreeMod n T.Rel 10 k D)
    (first : ∀ ⦃c⦄, c ∈ roots (withRoots T) n → ∀ ⦃X⦄, X <:+ L →
      FracPower c X → X.length < 36*c.length)
    (last : ∀ ⦃c⦄, c ∈ roots (withRoots T) n → ∀ ⦃X⦄, X <+: R →
      FracPower c X → X.length < 72*c.length) :
    Fits (roots (withRoots T) n) (n+(n-144)) (L++D++R) := by
  have pos : 1 ≤ n := by omega
  have fr : Sec72.Free (nextRoots T pos).set 10 D :=
    fun b h => free.2 b h.prim (fun j _ hj => h.fresh j hj)
  intro z hz W occ run
  have hz' := hz
  rw [←nextRoots_eq T (withRoots T) pos rfl] at hz'
  have bound := Sec72.Free.bnd (nextRoots T pos).rotate hz' fr
  have high := Nat.mul_le_mul_right z.length (show 236≤n+(n-144) by omega)
  rcases List.infix_append_iff.mp occ with inL|inR|⟨A,B,rfl,la,rb⟩
  · rcases List.infix_append_iff.mp inL with inL|inD|⟨A,B,rfl,la,db⟩
    · exact left.mono (by omega) z hz _ inL run
    · have := bound _ inD run;omega
    have := first hz la (Sec72.fracPower_infix run List.infix_append_left)
    have := bound _ db.isInfix (Sec72.fracPower_infix run List.infix_append_right)
    rw [List.length_append];omega
  · exact right.mono (by omega) z hz _ inR run
  have fb := last hz rb (Sec72.fracPower_infix run List.infix_append_right)
  have fa := Sec72.fracPower_infix run List.infix_append_left
  rw [List.length_append]
  rcases le_total A.length D.length with le|le
  · have inside := List.suffix_of_suffix_length_le la (List.suffix_append _ _) le
    have := bound _ inside.isInfix fa;omega
  obtain ⟨G,g⟩ := List.suffix_of_suffix_length_le (List.suffix_append _ _) la le
  rw [←g] at fa la ⊢
  obtain ⟨P,hP⟩ := la
  rw [←List.append_assoc] at hP
  have part : G <:+ L := ⟨P,List.append_cancel_right hP⟩
  have := first hz part (Sec72.fracPower_infix fa List.infix_append_left)
  have := bound _ (List.infix_refl _) (Sec72.fracPower_infix fa List.infix_append_right)
  rw [List.length_append];omega

theorem quiet_band (lb : 191 ≤ n)
    (ha : NewFree T a) (za : Z ∈ fixedWords T) (hit : ten a <:+: Z)
    (hb : NewFree T b) (yb : Y ∈ fixedWords T) (occ : ten b <:+: Y)
    (q1 : QuietPowers T a 36) (q2 : QuietPowers T b 72)
    (fv : FracPower a V) (long : 8*a.length < V.length)
    (fj : FracPower (invRev b) J) (deep : 9*b.length ≤ J.length)
    (x : F++V++K ∈ fixedWords T) (y : invRev K++(J++U) ∈ fixedWords T)
    (no : ∀ c X Y, F++V=X++[c] → J++U=invRev [c]++Y → False) :
    Flexible T (by omega) (T.can k ((F++V++K)++(invRev K++(J++U)))) := by
  have old := TailChart.fixed_strip (by omega) x
  have old' := TailChart.fixed_strip (by omega) y
  obtain ⟨L,D₁,D₂,D₃,R,tri,front,back,word⟩ := T.toTower.ih10_step le_rfl old.1 old'.1 no
  apply Flexible.of_strip (by omega)
  refine ⟨T.toTower.can_mem k le_rfl _,?_⟩
  rw [word]
  have left : L <+: F++V++K := by
    rw [front,List.append_assoc];exact List.prefix_append _ _
  have right : R <:+ invRev K++(J++U) := by
    rw [back,←List.append_assoc];exact List.suffix_append _ _
  refine middle_fit lb (old.2.infix left.isInfix) (old'.2.infix right.isInfix) tri.2.2.1 ?_ ?_
  · intro c hc X xs run
    exact buffer_left (by omega) ha (TailChart.fixed_strip (by omega) za).1 hit q1 tri.1 fv
      (by omega) ⟨F,front⟩ hc xs run
  · intro c hc X xs run
    exact buffer_right (by omega) hb (TailChart.fixed_strip (by omega) yb).1 occ q2 tri.2.1 fj
      (by omega) ⟨U,back⟩ hc xs run

#print axioms quiet_band
end Burnside253.Paths.WindowTurn
end

-- Burnside253/NearDense
section
-- SPDX-License-Identifier: GPL-3.0-only




namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Decided (fixedWords)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)}
  {a b C W I Z c L R P Q : Wd m}

theorem dense_mix (lb : 191 ≤ n) (sel : Selection.UpTo T k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    (ha : Selection.Root T' (k+1) a)
    (hb : Selection.Root T' (k+1) b) (lt : a.length < b.length)
    (sub : C++W <+: (List.replicate n a).flatten)
    (late : 115*a.length < C.length+W.length) (fr : FracPower b W)
    (ip : I <+: (List.replicate n a).flatten)
    (short : I.length < 2*a.length) (early : C.length < I.length+103*a.length)
    (na : NewFree T a) (old : Z ∈ T.Can k) (hit : ten a <:+: Z)
    (hc : Selection.Root T k c) (inside : ten c <:+: a)
    (x : L++I++R ∈ T'.Can (k+1)) (y : P++I++Q ∈ T'.Can (k+1)) :
    FreeGroup.mk (L++I++Q) ∉ relN T'.Rel (k+1) := by
  have one : 1 ≤ n := by omega
  have cap := near_limit one ha hb lt (show FracPower a W from
    ⟨n,List.infix_append_right.trans sub.isInfix⟩) fr
  have root : a <+: I := List.prefix_of_prefix_length_le (by
    have := S41.pow_prefix_pow a one
    rwa [S41.pow_one] at this) ip (by omega)
  have lit := inside.trans root.isInfix
  rw [can] at x y
  have x0 := TailChart.fixed_strip (by omega) x
  have y0 := TailChart.fixed_strip (by omega) y
  have oldcan : L++I++Q ∈ T.Can k := by
    obtain ⟨A,B,w⟩ := lit
    have x1 : L++A++ten c++(B++R) ∈ T.Can k := by
      have src := x0.1
      rw [←w] at src
      simpa only [List.append_assoc] using src
    have y1 : P++A++ten c++(B++Q) ∈ T.Can k := by
      have src := y0.1
      rw [←w] at src
      simpa only [List.append_assoc] using src
    rw [←w]
    simpa only [ten,List.append_assoc] using T.ih11 k le_rfl c _ _ _ _ hc.prim hc.red hc.fresh x1 y1 10 le_rfl
  have fit : Fits (roots (withRoots T) n) (n+44) (L++I++Q) := by
    intro z hz V occ fv
    rcases List.infix_append_iff.mp occ with fst | snd | ⟨Y,U,rfl,hy,hu⟩
    · exact x0.2 _ hz _ (fst.trans List.infix_append_left) fv
    · exact y0.2 _ hz _ (snd.trans List.infix_append_right) fv
    have tail := List.suffix_append L I
    have le : Y.length ≤ I.length := by
      by_contra! large
      have cross := List.suffix_of_suffix_length_le tail hy large.le
      have fi := Sec72.fracPower_infix fv (cross.isInfix.trans List.infix_append_left)
      have big := old_long lb ha hb lt sub late fr ip short early na old hit hz fi
      have rz : Selection.Root T k z := (Selection.root_iff one).mp hz
      obtain ⟨j,pref⟩ := S41.fracPower_cycle (Sec72.fracPower_infix fi lit)
        (inside.length_le.trans big.le)
      exact hc.excludes rz ⟨j,pref.isInfix⟩
    have part := List.suffix_of_suffix_length_le hy tail le
    have vu : Y++U <:+: I++Q :=
      List.infix_append_iff.mpr (.inr (.inr ⟨Y,U,rfl,part,hu⟩))
    apply y0.2 _ hz _ _ fv
    rw [List.append_assoc]
    exact vu.trans List.infix_append_right
  rw [same_kernel rels]
  apply Bridge.subword (by omega) rfl sel (widen (p:=44) ⟨oldcan,fit⟩ (by decide)) (List.infix_refl _)
  intro e
  have sz := congrArg List.length e
  rw [List.length_append,List.length_append,List.length_nil] at sz
  have := ha.prim.length_pos;omega

#print axioms dense_mix
end Burnside253.Paths.WindowTurn
end

-- Burnside253/NearRank
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Split according to whether the root itself contains an old separator.
If not, all old readings in its powers, and hence also the opposite
periodic arm, are short enough for the initial chart. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Decided (fixedWords)
open First BurnsideOdd.S71d Burnside253.Stage
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)}
  {a b C W I Z c L R P Q : Wd m}

theorem near_size (one : 1 ≤ n) (ha : Selection.Root T k a)
    (hb : Selection.Root T k b) (lt : a.length < b.length)
    (fa : FracPower a W) (fb : FracPower b W) (long : 10*a.length < W.length) :
    b.length ≤ W.length ∧ 2*a.length ≤ b.length := by
  obtain ⟨r,x⟩ := (frac_iff ha.prim [] W []).mp fa
  obtain ⟨s,y⟩ := (frac_iff hb.prim [] W []).mp fb
  have cx : (nextRoots T one).family.current (lineOf a ha.prim r) := ⟨_,ha,r,rfl⟩
  have cy : (nextRoots T one).family.current (lineOf b hb.prim s) := ⟨_,hb,s,rfl⟩
  have diff : lineOf a ha.prim r ≠ lineOf b hb.prim s := fun e =>
    lt.ne (congrArg Line.p e)
  have mt := x.common y le_rfl le_rfl le_rfl le_rfl
  rw [Nat.add_sub_cancel_left,List.length_nil] at mt
  have z : W.length < a.length + b.length := (overlap cx cy diff mt).2.1
  have cap : b.length < 10*a.length := by
    by_contra! bad
    exact (nextRoots T one).family.exclude cx cy bad 0 0
      (fun i hi => mt _ (by omega) (by change i < 10*a.length at hi;omega))
  omega

theorem near_rule [Stable T] (lb : 191 ≤ n) (odd : n%2=1)
    (sel : Selection.UpTo T k) (pos : 0 < k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    (X : Wd m) :
    T'.can (k+1) X = Decided.rule227 lb T X := by
  apply T'.toTower.can_eq_of_cls_mem le_rfl
  · rw [can,Decided.fixed_eq227 lb odd sel pos]
    exact ⟨X,rfl⟩
  have cls := ((Decided.spec227 lb T X).result227 lb).2.symm
  have eq := QuotientGroup.eq.mp cls
  apply QuotientGroup.eq.mpr
  change _ ∈ relN T'.Rel (k+1)
  rw [same_kernel rels]
  exact eq

set_option maxHeartbeats 1200000 in
theorem ForkPay.promote [Stable T] (six : Splice6 T) (lb : 191 ≤ n) (odd : n%2=1)
    (sel : Selection.UpTo T k) (pos : 0 < k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j) :
    ForkPay T' := by
  intro a b C W I ha hb lt sub late fr ip short early
  have one : 1 ≤ n := by omega
  have na : NewFree T a := ⟨ha.prim,ha.red,fun j hj => by rw [←rels j hj];exact ha.fresh j hj⟩
  have nb : NewFree T b := ⟨hb.prim,hb.red,fun j hj => by rw [←rels j hj];exact hb.fresh j hj⟩
  obtain ⟨Z,za,hit⟩ := ha.short one
  obtain ⟨Y,yb,occ⟩ := hb.short one
  rw [can] at za yb
  have old := (TailChart.fixed_strip (by omega) za).1
  by_cases free : Sec72.Free (nextRoots T one).set 10 a
  swap
  · unfold Sec72.Free at free
    push Not at free
    obtain ⟨c,hc,inside⟩ := free
    exact .inl (dense_mix lb sel can rels ha hb lt sub late fr ip short early na old hit hc inside)
  right
  have fw : FracPower a W := ⟨n,List.infix_append_right.trans sub.isInfix⟩
  obtain ⟨long,over⟩ := near_size one ha hb lt fw fr (by omega)
  have q1 : QuietPowers T a 36 := fun _ hc _ fr run => by
    have := count_first one na old hit free hc fr run
    omega
  have q2 : QuietPowers T b 72 :=
    fun _ hc _ => count_next one na old hit q1 hb.prim fw fr long over hc
  intro F V J K U fv size fj deep x y no
  rw [can] at x y
  have band := quiet_band lb na za hit nb yb occ q1 q2 fv size fj deep x y no
  rw [near_rule lb odd sel pos can rels]
  have result := held_normal (G:=[]) lb odd six sel pos na za hit fv size
    (by rw [List.append_nil];exact x) y (by rw [List.append_nil];exact no) (quiet_to37 q1)
    (by rw [List.append_nil];exact band)
  rw [List.append_nil] at result
  obtain ⟨z,pz⟩ := List.prefix_of_prefix_length_le (List.take_prefix 1 V) (List.take_prefix (3*a.length+1) V) (by simp only [List.length_take];omega)
  exact (show F++V.take 1 <+: F++V.take (3*a.length+1) from ⟨z,by rw [List.append_assoc,pz]⟩).trans result

theorem ForkPay.seed {U : TowerFull m n 10 0 ((1 : ℕ) : ℕ∞)}
    (one : 1 ≤ n) (hs : U.toTower.RelSpecUpTo 1)
    (nf : ∀ W, W ∈ U.Can 1 ↔ NF n W) : ForkPay U := by
  intro a b C W I ha hb lt sub late fr ip short early
  left
  intro L R P Q x y
  have cap := near_limit one ha hb lt (show FracPower a W from
    ⟨n,List.infix_append_right.trans sub.isInfix⟩) fr
  have root : a <+: I := List.prefix_of_prefix_length_le (by
    have := S41.pow_prefix_pow a one
    rwa [S41.pow_one] at this) ip (by omega)
  rcases run_or_break (FreeGroup.IsReduced.infix ha.red List.infix_append_left)
    (List.length_pos_iff.mp ha.prim.length_pos) with ⟨e,c,ec⟩|⟨c,d,hit,ne⟩
  · have h : a=(List.replicate e [c]).flatten := by rwa [List.flatten_replicate_singleton]
    have hi := ha.prim _ _ h
    rw [hi,S41.pow_one] at h
    exfalso
    apply ha.fresh 1 le_rfl
    rw [(hs 1 le_rfl).1 rfl,h]
    refine ⟨[c],rfl,?_,rfl⟩
    change FreeGroup.IsReduced (_ ++ _)
    rw [List.flatten_replicate_singleton,← List.replicate_add]
    exact isReduced_rep _ _
  have u := (nf _).mp x
  have v := (nf _).mp y
  refine U.ih9 _ le_rfl _ _ ?_ (List.infix_refl _) ?_
  swap
  · intro e
    have sz := congrArg List.length e
    simp only [List.length_append,List.length_nil] at sz
    have := ha.prim.length_pos;omega
  apply (nf _).mpr
  exact NF.glue (u.infix List.infix_append_left)
    (v.infix (by rw [List.append_assoc];exact List.infix_append_right))
    (hit.trans root.isInfix) ne

#print axioms ForkPay.seed
#print axioms ForkPay.promote
#print axioms ForkPay.near
end Burnside253.Paths.WindowTurn
end

-- Burnside253/NearQuiet
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Decided (fixedWords)
open First BurnsideOdd.S71d Burnside253.Stage
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)}
  {a b C W I Z c L R P Q : Wd m}

set_option maxHeartbeats 1200000 in
theorem RecoverArm.force_dense [Stable T] (six : Splice6 T) (lb : 191 ≤ n) (odd : n%2=1)
    (sel : Selection.UpTo T k) (pos : 0 < k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    {F H R S : Wd m}
    (h : RecoverArm T' (F++H++R) (F++C) W b)
    (ready : Ready T' (withRoots T') F H R a S)
    (sub : C++W <+: (List.replicate n a).flatten)
    (large : 110*a.length < C.length+W.length)
    (hb : Selection.Root T' (k+1) b) (lt : a.length < b.length)
    (fr : FracPower b W) (wide : 10*a.length < W.length)
    (sh : H.length ≤ 94*a.length) :
    ¬QuietPowers T a 36 := by
  intro q1
  have ha := ready.root
  have one : 1 ≤ n := by omega
  have na : NewFree T a := ⟨ha.prim,ha.red,fun j hj => by rw [←rels j hj];exact ha.fresh j hj⟩
  have nb : NewFree T b := ⟨hb.prim,hb.red,fun j hj => by rw [←rels j hj];exact hb.fresh j hj⟩
  obtain ⟨Z,za,hit⟩ := ha.short one
  obtain ⟨Y,yb,occ⟩ := hb.short one
  rw [can] at za yb
  have old := (TailChart.fixed_strip (by omega) za).1
  apply h.no_five ready sub large hb lt wide sh
  have fw : FracPower a W := ⟨n,List.infix_append_right.trans sub.isInfix⟩
  obtain ⟨long,over⟩ := near_size one ha hb lt fw fr wide
  have q2 : QuietPowers T b 72 :=
    fun _ hc _ => count_next one na old hit q1 hb.prim fw fr long over hc
  intro G V J K U fv size fj deep x y no
  rw [can] at x y
  have band := quiet_band lb na za hit nb yb occ q1 q2 fv size fj deep x y no
  rw [near_rule lb odd sel pos can rels]
  have result := held_normal (G:=[]) lb odd six sel pos na za hit fv size
    (by rw [List.append_nil];exact x) y (by rw [List.append_nil];exact no) (quiet_to37 q1)
    (by rw [List.append_nil];exact band)
  rwa [List.append_nil] at result

#print axioms RecoverArm.force_dense
end Burnside253.Paths.WindowTurn
end

-- Burnside253/StrongSix
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Six common copies in the actual chart suffice for the entire
descending solution, assuming ten copies occur somewhere in the old
language. The location of the drop is at most one period beyond
the first strict mark. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Burnside253.Step (withRoots)
open Descending (Chain entry live)
open Decided (fixedWords)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {X : Config m} {p : ℕ → ℕ} {L U W Z a : Wd m} {A : Chain}
    {g : Cube T (withRoots T) hn N p X}

theorem Index.early_raw {v} {I : Square.Span}
    (ix : Index (nextRoots T hn) N p X)
    (ha : NewFree T a) (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (ex : X.w = L++(List.replicate 6 a).flatten++U)
    (rich45 : Square.Rich (nextRoots T hn) X.w v I)
    (later : L.length < I.start) (early : I.stop < L.length+6*a.length) :
    ∃ J : Square.Span, Square.Rich (nextRoots T hn) X.w v J ∧ L.length < J.start ∧ J.start ≤ L.length+a.length ∧
      J.stop < L.length+3*a.length := by
  rcases le_or_gt I.start (L.length+a.length) with left|right
  · have b := raw_stop ha old sub ex rich45 left (by omega)
    exact ⟨I,rich45,later,left,by omega⟩
  have pa := ha.1.length_pos
  let J : Square.Span := ⟨I.start-a.length,I.width⟩
  have js : J.start+a.length = I.start := by simp only [J];omega
  have jw : J.width = I.width := rfl
  have je : J.stop+a.length = I.stop := by unfold Square.Span.stop;omega
  have bl := Index.block_shift ex (by decide)
  have hit : Square.Rich (nextRoots T hn) X.w v J :=
    bl.symm.rich45 rich45 (by omega) (by omega) (by omega) jw.symm
  exact ix.early_raw ha old sub ex hit (by omega) (by omega)
termination_by I.start
decreasing_by omega

theorem Records.solve_old_six [Stable T] (h : Records g A)
    (mix : Splice6 T) (lb : 191 ≤ n) (ix : Index (nextRoots T hn) N p X)
    (frontier : ∀ d, Forward ix d) (ha : NewFree T a) (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (ex : X.w = L++(List.replicate 6 a).flatten++U)
    (other : joinAt a 6 L W ∈ fixedWords T)
    (head : On N i) (bound : (X.s i).start ≤ L.length+a.length)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j) :
    Incoming.solve A n i = false := by
  have old := (TailChart.fixed_strip (by omega) fixed).1
  have pa := ha.1.length_pos
  have earlier {t : ℕ} (ht : On N t) (first : (X.s t).start ≤ L.length+2*a.length)
      (last : (X.s t).stop < L.length+4*a.length) :
      Incoming.step A n zero t = false :=
    mix_left mix h ix frontier tg lb ha fixed sub other ex ht (by omega)
  have present {d} {I : Square.Span} (raw : Square.Rich (nextRoots T hn) X.w d I)
      (lo : (X.s i).start < I.start) (fst : I.start ≤ L.length+2*a.length)
      (stop : I.stop < L.length+4*a.length) :
      Incoming.solve A n i = false ∨ ∃ j, On N j ∧ X.s j=I ∧ p j=d := by
    by_cases hit : ∃ j, On N j ∧ X.s j=I ∧ p j=d
    · exact .inr hit
    left
    obtain ⟨t,it,ot,first,late⟩ := Index.final_before X (u:=I.start-1) head (by omega)
    have bar := LetterBlock.bar raw
    have order : (X.s t).start < I.start := by omega
    have endt := (ix.bar ot).order bar order
    apply Incoming.segment_zero (h.isOn.mpr ot) _ _ head.1 it
    · intro v lv vt
      have hv : On N v := ⟨lv,vt.trans ot.2⟩
      have := (ix.le_start hv ot).mp vt
      exact earlier hv (by omega) ((ix.le_stop hv ot vt).trans_lt (by omega))
    left
    by_cases nxt : On N (t+1)
    swap
    · exact .inl (fun e => nxt (h.isOn.mp e))
    have after : I.start < (X.s (t+1)).start := by
      have := late nxt
      by_contra! bad
      obtain ⟨eq,pq⟩ := (ix.bar nxt).inject bar (by omega)
      exact hit ⟨_,nxt,eq,pq⟩
    obtain ⟨D,c,e,R,hc,he,split,lh,le⟩ := hidden_two_tens bar raw.width
    have h₁ := ((ix.bar ot).contact bar order).2
    have h₂ := (bar.contact (ix.bar nxt) after).1
    exact (h.silent_pair ot nxt split hc he (by unfold Square.Span.contact at h₁;omega)
      (by have := raw.width; unfold Square.Span.contact Square.Span.stop at h₂;omega)).1
  by_cases no : ∃ j, i ≤ j ∧ On N j ∧ L.length < (X.s j).start ∧
      (X.s j).start ≤ L.length+a.length ∧ (X.s j).stop < L.length+3*a.length
  · obtain ⟨j,ij,hj,lo,fst,stop⟩ := no
    let J : Square.Span := ⟨(X.s j).start+a.length,(X.s j).width⟩
    have js : J.start=(X.s j).start+a.length := rfl
    have je : J.stop=(X.s j).stop+a.length := by unfold Square.Span.stop;simp [J];omega
    have rich45 : Square.Rich (nextRoots T hn) X.w (p j) J :=
      (Index.block_shift ex (by decide)).rich45 (ix.rich45 hj) (by omega) (by omega) (by omega) rfl
    rcases present rich45 (by omega) (by omega) (by omega) with done|⟨u,hu,st,per⟩
    · exact done
    rw [←st] at js je
    have lt : j < u := lt_of_not_ge (fun bad => by
      have := (ix.le_start hu hj).mp bad
      omega)
    obtain ⟨t,jt,tu,drop⟩ := Incoming.drop_between lt per
    have it := ij.trans jt
    have on : On N t := ⟨head.1.trans_le it,tu.le.trans hu.2⟩
    have endu : (X.s u).stop < L.length+4*a.length := by omega
    apply Incoming.segment_zero (h.isOn.mpr on) _ _ head.1 it
    · intro v lv vt
      have hv : On N v := ⟨lv,vt.trans on.2⟩
      have := (ix.le_start hv hu).mp (vt.trans tu.le)
      exact earlier hv (by omega) ((ix.le_stop hv hu (by omega)).trans_lt endu)
    · right
      have on' : On N (t+1) := ⟨by omega,Nat.le_trans tu hu.2⟩
      rwa [h.period _ (h.isOn.mpr on'),h.period _ (h.isOn.mpr on)]
  have start : (X.s i).start ≤ L.length := by
    by_contra! bad
    have en := ix.stop_in_power (z:=a.length) ha old sub ex head bound (by omega)
    exact no ⟨i,le_rfl,head,bad,bound,by omega⟩
  have ends {u} (on : On N u) (late : L.length < (X.s u).start) :
      Incoming.solve A n i = false ∨ L.length+6*a.length ≤ (X.s u).stop := by
    by_cases bad : L.length+6*a.length ≤ (X.s u).stop
    · exact .inr bad
    obtain ⟨J,rich45,l,r,s⟩ := ix.early_raw ha old sub ex (ix.rich45 on) late (by omega)
    rcases present rich45 (by omega) (by omega) (by omega) with done|⟨j,hj,sj,pj⟩
    · exact .inl done
    rw [←sj] at l r s
    exact (no ⟨j,(ix.le_start head hj).mpr (by omega),hj,l,r,s⟩).elim
  obtain ⟨t,it,ot,front,back⟩ := Index.final_before X head start
  by_cases early : Incoming.solve A n i=false
  · exact early
  have en := ix.stop_in_power (z:=0) ha old sub ex ot (by simpa using front) (by omega)
  apply Incoming.segment_zero (h.isOn.mpr ot) _ _ head.1 it
  · intro v lv vt
    have hv : On N v := ⟨lv,vt.trans ot.2⟩
    have := (ix.le_start hv ot).mp vt
    exact earlier hv (by omega) ((ix.le_stop hv ot vt).trans_lt (by omega))
  left
  by_cases nxt : On N (t+1)
  swap
  · exact .inl (fun e => nxt (h.isOn.mp e))
  have ends (u : On N (t+1)) : L.length+6*a.length ≤ (X.s (t+1)).stop :=
    (ends u (back u)).resolve_left early
  obtain ⟨b,hb,hit,_⟩ := ha.hidden_root hn old sub
  obtain ⟨P,Q,V,e,lo,len,tail⟩ := double_cyclic pa hit
  have le := congrArg List.length e
  simp only [List.length_append,length_flatten_replicate] at le
  have size := len
  rw [List.length_append] at size
  have off : ∃ z : ℕ, (z=1 ∨ z=2) ∧ (X.s t).stop ≤ L.length+z*a.length+P.length ∧
      (On N (t+1) → L.length+z*a.length+P.length+a.length+(ten b).length ≤ (X.s (t+1)).start)  := by
    by_cases small : (X.s t).stop ≤ L.length+a.length+P.length
    · refine ⟨1,.inl rfl,by omega,?_⟩
      · intro u
        by_contra! bad
        have := ix.stop_in_power (z:=4*a.length) ha old sub ex u (by omega) (by omega)
        have := ends u
        omega
    refine ⟨2,.inr rfl,by omega,?_⟩
    · intro u
      have := ix.split_six ha.1 ex hb e len ot u front (ends u) (by omega)
      omega
  obtain ⟨z,early,before,after⟩ := off
  let H := L++(List.replicate z a).flatten++P
  have cut : L++(List.replicate 6 a).flatten =
      H++ten b++Q++ten b++(V++(List.replicate (6-(z+3)) a).flatten) := by
    conv => lhs;arg 2;rw [show 6=z+3+(6-(z+3)) by omega,flatten_replicate_add,flatten_replicate_add,e]
    simp only [H,List.append_assoc]
  have hl : H.length = L.length+z*a.length+P.length := by
    simp only [H,List.length_append,length_flatten_replicate]
  rw [cut,List.append_assoc (H++ten b++Q++ten b)] at ex
  exact (h.silent_pair ot nxt ex hb hb (by omega) (by
    have := after nxt
    simp only [List.length_append]
    omega)).1

#print axioms Records.solve_old_six
end Burnside253.Paths.Track
end

-- Burnside253/StrongMark
section
-- SPDX-License-Identifier: GPL-3.0-only






namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track
open Burnside253.Step (withRoots)
open Decided (fixedWords)
open Descending (Chain entry live)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ} {X Y Z a b P Q U V F G H K : Wd m}
    {A : Chain} {g : Cube T (withRoots T) hn N p O}

theorem full_mark [Stable T] (ha : NewFree T a) (lb : 191 ≤ n) (mix : Splice6 T)
    (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (mem : X ∈ fixedWords T) (ix : Index (nextRoots T hn) N p O) (h : Records g A)
    (front : ∀ d, Forward ix d) (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (xo : F++(List.replicate 6 a).flatten <+: O.w)
    (xx : F++(List.replicate 6 a).flatten <+: X)
    (hb : Selection.Root T k b) (lit : ten b <:+: a) :
    ReachesLeft (g.v (Incoming.solve A n)).w X F := by
  obtain ⟨Q,q⟩ := xo
  obtain ⟨R,r⟩ := xx
  have alt : joinAt a 6 F R ∈ fixedWords T := by rw [joinAt,r];exact mem
  have pos := ha.1.length_pos
  let x := Incoming.solve A n
  by_cases turned : ∃ i, On N i ∧ x i = true
  swap
  · have same : g.v x = g.v zero := by
      apply g.agree
      intro j hj
      cases bit : x j
      · rfl
      exact (turned ⟨j,hj,bit⟩).elim
    exact ⟨_,by rw [show Incoming.solve A n=x from rfl,same,g.start];exact ⟨_,q⟩,⟨_,r⟩,
      by rw [List.length_append,length_flatten_replicate];omega⟩
  obtain ⟨i,hi,bit,before⟩ := first_turn turned
  have st : F.length+a.length < (O.s i).start := by
    by_contra! early
    exact Bool.noConfusion ((h.solve_old_six mix lb ix front ha fixed sub q.symm alt hi early tg).symm.trans bit)
  obtain ⟨L,C,lit⟩ := lit
  have place : O.w = F++L++ten b++(C++(List.replicate 5 a).flatten++Q) := by
    conv => lhs;rw [←q,show 6=5+1 by decide,List.replicate_succ,List.flatten_cons]
    conv => lhs;arg 1;arg 2;arg 1;rw [←lit]
    simp only [List.append_assoc]
  have first : F++L++ten b <+: F++(List.replicate 6 a).flatten := by
    refine ⟨C++(List.replicate 5 a).flatten,?_⟩
    rw [←List.append_assoc, List.append_assoc F, List.append_assoc F,lit]
    simp only [List.replicate_succ,List.flatten_cons,List.append_assoc]
  have head : (F++L++ten b).length ≤ (O.s i).start := by
    rw [←lit,List.length_append,List.length_append] at st
    rw [List.length_append,List.length_append];omega
  obtain ⟨W,u,v,wide⟩ := g.near_protect hi bit before place hb head
  rw [List.length_append] at wide
  have seen : F++(List.replicate 6 a).flatten <+: O.w := ⟨_,q⟩
  rcases le_total W.length (F++(List.replicate 6 a).flatten).length with short|long
  · exact ⟨W,v,(List.prefix_of_prefix_length_le u seen short).trans ⟨_,r⟩,by omega⟩
  exact ⟨_,(List.prefix_of_prefix_length_le seen u long).trans v,⟨_,r⟩,
    by rw [List.length_append,length_flatten_replicate];omega⟩


open WindowTurn
open FreeGroup (invRev)

theorem dense_visible [Stable T] [Splice6 T] (lb : 191 ≤ n)
    (ha : NewFree T a) (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (thick : ¬QuietPowers T a 36) :
    ∀ j, ∃ c, Selection.Root T k c ∧ ten c <:+: a.rotate j := by
  intro j
  by_contra! miss
  have one : 1 ≤ n := by omega
  obtain ⟨fresh,W,fix,hit⟩ := ha.fixed_rotation lb fixed sub j
  have free : Sec72.Free (nextRoots T one).set 10 (a.rotate j) :=
    fun c hc => miss c hc
  have quiet : QuietPowers T (a.rotate j) 36 := by
    intro c hc Y fr run
    have := count_first one fresh (TailChart.fixed_strip (by omega) fix).1 hit free hc fr run
    omega
  obtain ⟨j',eq⟩ := List.IsRotated.symm (show List.IsRotated a (a.rotate j) from ⟨j,rfl⟩)
  exact thick (eq ▸ quiet.rotate j')

variable {I J : Wd m}
theorem dense_front [Stable T] (lb : 191 ≤ n) (mix : Splice6 T)
    (odd : n%2=1) (sel : Selection.UpTo T k) (pos : 0 < k)
    (ha : NewFree T a) (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (thick : ¬QuietPowers T a 36)
    (mem : X ∈ fixedWords T)
    (fx : F++K <+: X) (fo : F++K <+: Y) (fr : FracPower a K)
    (deep : 6*a.length ≤ K.length) (band : Flexible T (by omega) Y) :
    ReachesLeft (Decided.rule227 lb T Y) X F := by
  obtain ⟨j,hit⟩ := S44.rot_pow_prefix (k:=6) ha.1.length_pos fr deep
  obtain ⟨fresh,W,hw,occ⟩ := ha.fixed_rotation lb fixed sub j
  obtain ⟨c,hc,lit⟩ := dense_visible lb ha fixed sub thick j
  obtain ⟨N,p,O,A,g,ix,e,h,tg,front⟩ := flex_front (by omega) band
  have comp := Computed.make g ix h tg
  have code := ((Decided.band227 lb odd sel pos).mp comp).2
  rw [e] at code
  rw [code]
  have pre : F++(List.replicate 6 (a.rotate j)).flatten <+: F++K := by
    obtain ⟨U,t⟩ := hit
    exact ⟨U,by rw [List.append_assoc,t]⟩
  exact full_mark fresh lb mix hw occ mem ix h front tg
    (pre.trans (by rwa [e])) (pre.trans fx) hc lit

theorem dense_band [Stable T] (lb : 191 ≤ n) (odd : n%2=1) (mix : Splice6 T)
    (sel : Selection.UpTo T k) (pos : 0 < k)
    (ha : NewFree T a) (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (thick : ¬QuietPowers T a 36)
    (fr : FracPower a K) (long : 7*a.length < K.length)
    (mem : F++K++I ∈ fixedWords T) (right : invRev I++J ∈ fixedWords T)
    (bound : ∀ c P Z, F++K=P++[c] → J=invRev [c]++Z → False)
    (band : Flexible T (by omega) (T.can k ((F++K++I)++(invRev I++J)))) :
    F++K.take 1 <+: Decided.rule227 lb T ((F++K++I)++(invRev I++J)) := by
  have old := (Decided.fixed_spec227 lb odd sel pos).1
  obtain ⟨L,D₁,D₂,D₃,R,tri,cut,_,word⟩ := T.toTower.ih10_step le_rfl
    (old.ih2 mem) (old.ih2 right) bound
  obtain ⟨j,hit⟩ := S44.rot_pow_prefix (k:=7) ha.1.length_pos fr long.le
  let V := (List.replicate 6 (a.rotate j)).flatten
  have pre7 : V++a.rotate j <+: K := by
    unfold V
    rw [show 7=6+1 by decide,flatten_replicate_add,S41.pow_one] at hit
    exact hit
  obtain ⟨c,hc,lit⟩ := dense_visible lb ha fixed sub thick j
  obtain ⟨G,g⟩ := pre7
  have alt : (F++V)++(a.rotate j++G) = F++K := by rw [←g];simp only [List.append_assoc]
  have keep : (F++V).length ≤ L.length := by
    by_contra! bad
    have s : a.rotate j++G <:+ F++K := ⟨_,alt⟩
    have o : D₁ <:+ F++K := ⟨L,cut.symm⟩
    have cmp := congrArg List.length (alt.trans cut)
    simp only [List.length_append] at cmp bad ⊢
    have sub := List.suffix_of_suffix_length_le s o (by rw [List.length_append];omega)
    exact tri.1.2 c hc.prim (fun i _ hi => hc.fresh i hi)
      (lit.trans (List.infix_append_left.trans sub.isInfix))
  have px : F++V <+: F++K := ⟨_,alt⟩
  have r := dense_front lb mix odd sel pos ha fixed sub thick mem
    (px.trans (List.prefix_append _ _)) (Y:=T.can k ((F++K++I)++(invRev I++J))) (by
      rw [word]
      exact (List.prefix_of_prefix_length_le px (show L <+: F++K from ⟨_,cut.symm⟩) keep).trans
        ((List.prefix_append _ _).trans (List.prefix_append _ _)))
    (Sec72.fracPower_infix fr (show V <:+: K by rw [←g];exact List.infix_append_left.trans List.infix_append_left))
    (by unfold V;rw [length_flatten_replicate,List.length_rotate]) band
  have ee (W : Wd m) : Decided.rule227 lb T W = Decided.rule227 lb T (T.can k W) := old.can_ext _
  rw [ee]
  obtain ⟨A,u,v,w⟩ := r
  have left : F++K.take 1 <+: F++K++I := by
    have x : F++K.take 1 <+: F++K := ⟨K.drop 1,by rw [List.append_assoc,List.take_append_drop]⟩
    exact x.trans (List.prefix_append _ _)
  exact (List.prefix_of_prefix_length_le left v (by rw [List.length_append,List.length_take];omega)).trans u

#print axioms dense_front
#print axioms dense_band
end Burnside253.Paths.Hub
end

-- Burnside253/StrongOpp
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Decided (fixedWords)
variable {m n k d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {a b F X D Z L R U V c Y J K W E : Wd m}

theorem cycle_prior (fr : FracPower b (invRev J++W)) (fw : FracPower a W)
    (wide : b.length ≤ W.length) (len : b.length ≤ J.length) :
    FracPower (invRev a) (J.take b.length) := by
  let t := b.length
  have l : (J.take t).length = t := by rw [List.length_take]; unfold t;omega
  have e : invRev (J.take t) = W.take t := by
    apply List.ext_getElem?
    intro j
    by_cases hit : j < t
    swap
    · rw [List.getElem?_eq_none (by rw [FreeGroup.invRev_length,l];omega),
        List.getElem?_eq_none (by rw [List.length_take];omega)]
    let P := invRev (J.drop t)
    let Q := invRev (J.take t)
    have split : P++Q = invRev J := by
      unfold P Q
      rw [←FreeGroup.invRev_append,List.take_append_drop]
    have sq : Q.length=t := by unfold Q;rw [FreeGroup.invRev_length,l]
    rw [←split] at fr
    have p := fr.period (P.length+j) (by rw [List.length_append,List.length_append]; unfold t at *;omega)
    rw [List.getElem?_append_left (by rw [List.length_append];omega),
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_right (by rw [List.length_append];unfold t at *;omega),
      show P.length+j+b.length-(P++Q).length=j by rw [List.length_append]; unfold t at *;omega] at p
    rw [List.getElem?_take_of_lt hit]
    exact p
  have part := fracPower_invRev (Sec72.fracPower_infix fw (List.take_prefix t W).isInfix)
  rw [←e,FreeGroup.invRev_invRev] at part
  exact part

theorem left_line (one : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (hit : ten a <:+: Z) (free : FreeMod n T.Rel 10 k D)
    (fr : FracPower a V) (long : 4*a.length ≤ V.length) (src : V <:+ L++D)
    (hc : c ∈ roots (withRoots T) n) (xs : X <:+ L) (run : FracPower c X) :
    FracPower a X := by
  have dl : D.length < V.length := by
    by_contra! le
    have sub := List.suffix_of_suffix_length_le src (List.suffix_append _ _) le
    have := buffer_free one ha old hit free fr sub.isInfix
    omega
  obtain ⟨Y,eq⟩ := List.suffix_of_suffix_length_le (List.suffix_append L D) src dl.le
  rw [←eq] at fr src long
  have pre := Sec72.fracPower_infix fr List.infix_append_left
  have post := Sec72.fracPower_infix fr List.infix_append_right
  have size := buffer_free one ha old hit free post (List.infix_refl _)
  rw [List.length_append] at long
  obtain ⟨P,hP⟩ := src
  rw [←List.append_assoc] at hP
  have tail : Y <:+ L := ⟨P,List.append_cancel_right hP⟩
  rcases le_total X.length Y.length with le|le
  · exact Sec72.fracPower_infix pre (List.suffix_of_suffix_length_le xs tail le).isInfix
  have yr := Sec72.fracPower_infix run (List.suffix_of_suffix_length_le tail xs le).isInfix
  have := splice_overlap one (D:=withRoots T) rfl ha.1 ha.2.2 old hit hc pre yr
  omega

theorem right_line (one : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (hit : ten a <:+: Z) (free : FreeMod n T.Rel 10 k D)
    (fr : FracPower (invRev a) V) (long : 4*a.length ≤ V.length) (src : V <+: D++R)
    (hc : c ∈ roots (withRoots T) n) (xs : X <+: R) (run : FracPower c X) :
    FracPower a (invRev X) := by
  have cf : Selection.Root T k c := (Selection.root_iff one).mp hc
  have hi : invRev c ∈ roots (withRoots T) n := (Selection.root_iff one).mpr (cf.inverse le_rfl)
  have fr' := fracPower_invRev fr
  rw [FreeGroup.invRev_invRev] at fr'
  obtain ⟨P,hP⟩ := src
  obtain ⟨Q,hQ⟩ := xs
  have sr : invRev V <:+ invRev R++invRev D := ⟨invRev P,by
    simpa only [FreeGroup.invRev_append] using congrArg invRev hP⟩
  have xr : invRev X <:+ invRev R := ⟨invRev Q,by
    simpa only [FreeGroup.invRev_append] using congrArg invRev hQ⟩
  exact left_line one ha old hit (T.toTower.freeMod_invRev le_rfl free)
    fr' (by rwa [FreeGroup.invRev_length]) sr hi xr (fracPower_invRev run)

def Opposed (T : TowerFull m n 10 0 (k : ℕ∞)) (a : Wd m) : Prop :=
  ∃ c X Y, Selection.Root T k c ∧ FracPower c X ∧ FracPower c Y ∧
    FracPower a X ∧ FracPower a (invRev Y) ∧
    c.length < X.length ∧ c.length < Y.length ∧
    109*c.length < X.length+Y.length

end Burnside253.Paths.WindowTurn
end
