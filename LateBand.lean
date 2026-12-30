module
public import CyclicBase
public import EarlyCredit
public import Stage22
public import Stage23
public import Stage24
public import Stage25

@[expose] public section

-- Burnside253/StrongBand
section
-- SPDX-License-Identifier: GPL-3.0-only




namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Decided (fixedWords)
variable {m n k d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {a b F X D Z L R U V c Y J K W E : Wd m}

private theorem opposed_fit [Stable T] [Splice6 T] {A B : Wd m}
    (mix : Mix T) (lb : 191 ≤ n) (ha : A ∈ fixedWords T) (hb : B ∈ fixedWords T)
    (la : L <+: A) (rb : R <:+ B) (can : L++D++R ∈ T.Can k)
    (left : Fits (roots (withRoots T) n) (n+27) L)
    (right : Fits (roots (withRoots T) n) (n+27) R)
    (free : FreeMod n T.Rel 10 k D)
    (first : ∀ ⦃c⦄, c ∈ roots (withRoots T) n → ∀ ⦃X⦄, X <:+ L →
      FracPower c X → FracPower a X)
    (last : ∀ ⦃c⦄, c ∈ roots (withRoots T) n → ∀ ⦃X⦄, X <+: R →
      FracPower c X → FracPower a (invRev X)) (none : ¬Opposed T a) :
    Flexible T (by omega) (L++D++R) := by
  have pos : 1 ≤ n := by omega
  have mid : Fits (roots (withRoots T) n) 20 D := by
    rw [← nextRoots_eq T (withRoots T) pos rfl]
    have f : Sec72.Free (nextRoots T pos).set 10 D :=
      fun b h => free.2 b h.prim (fun j _ hj => h.fresh j hj)
    intro b h W sub fr
    have := Sec72.Free.bnd (nextRoots T pos).rotate h f W sub fr
    omega
  have le : CreditFit T (L++D) := credit_of_fits (T:=T) (by omega) ((left.append mid).mono (by omega))
  have er : CreditFit T (invRev (D++R)) := by
    apply credit_of_fits (by omega)
    have z := (mid.append right).mono (show (20+(n+27)) ≤ n+(n-144) by omega)
    rw [← nextRoots_eq T (withRoots T) pos rfl] at z ⊢
    exact next_inv_fit T pos z
  by_contra bad
  obtain ⟨P,W,Q,c,e,pl,_,qr,_,root,fw,_,over,_,_,_,plong,qlong⟩ :=
    crossing_credit_full mix lb ha hb la rb can le er bad
  obtain ⟨X,rfl⟩ := pl
  obtain ⟨Y,rfl⟩ := qr
  have eq : X++D++Y=W := by
    apply List.append_cancel_right (bs:=Q)
    apply List.append_cancel_left (as:=P)
    simpa only [List.append_assoc] using e
  rw [←eq] at fw over plong qlong
  have hit := (Selection.root_iff pos).mpr root
  have fx := Sec72.fracPower_infix fw (List.infix_append_left.trans List.infix_append_left)
  have fy := Sec72.fracPower_infix fw List.infix_append_right
  have fd := Sec72.fracPower_infix fw (List.infix_append_right.trans List.infix_append_left)
  have cut := mid _ hit _ (List.infix_refl _) fd
  have floor := Nat.mul_le_mul_right c.length (show 119≤n-72 by omega)
  simp only [List.length_append] at over plong qlong
  exact none ⟨c,X,Y,root,fx,fy,first hit (List.suffix_append _ _) fx,
    last hit (List.prefix_append _ _) fy,by omega,by omega,by omega⟩

theorem opposed_band [Stable T] [Splice6 T] (mix : Mix T) (odd : n%2=1) (lb : 191 ≤ n)
    (ha : NewFree T a) (za : Z ∈ fixedWords T) (hit : ten a <:+: Z)
    (none : ¬Opposed T a)
    (fv : FracPower a V) (long : 7*a.length < V.length)
    (fj : FracPower (invRev a) J) (deep : 4*a.length ≤ J.length)
    (x : F++V++K ∈ fixedWords T) (y : invRev K++(J++U) ∈ fixedWords T)
    (no : ∀ c X Y, F++V=X++[c] → J++U=invRev [c]++Y → False) :
    Flexible T (by omega) (T.can k ((F++V++K)++(invRev K++(J++U)))) := by
  have old := TailChart.fixed_strip35 mix (by omega) odd x
  have old' := TailChart.fixed_strip35 mix (by omega) odd y
  obtain ⟨L,D₁,D₂,D₃,R,tri,front,back,word⟩ := T.toTower.ih10_step le_rfl old.1 old'.1 no
  rw [word]
  have left : L <+: F++V++K := by
    rw [front,List.append_assoc];exact List.prefix_append _ _
  have right : R <:+ invRev K++(J++U) := by
    rw [back,←List.append_assoc];exact List.suffix_append _ _
  have can : L++D₃++R ∈ T.Can k := by rw [←word];exact T.toTower.can_mem k le_rfl _
  refine opposed_fit mix lb x y left right can (old.2.infix left.isInfix) (old'.2.infix right.isInfix) tri.2.2.1 ?_ ?_ none
  · intro c hc X xs run
    exact left_line (by omega) ha (TailChart.fixed_strip (by omega) za).1 hit tri.1 fv
      (by omega) ⟨F,front⟩ hc xs run
  · intro c hc X xs run
    exact right_line (by omega) ha (TailChart.fixed_strip (by omega) za).1 hit tri.2.1 fj
      (by omega) ⟨U,back⟩ hc xs run

#print axioms opposed_band
end Burnside253.Paths.WindowTurn
end

-- Burnside253/StrongTrace
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {a b C W I Z c U V X Y : Wd m}

private theorem pair_count (limit : Sec72.Bnd c d a) (gap : ¬FracPower c a)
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


theorem long_inside {r : ℕ} (_pr : 0 < r) (fx : FracPower a X) (gx : FracPower c X)
    (len : 2*r ≤ X.length) (wide : r ≤ a.length) :
    ∃ V, V <:+: a ∧ FracPower c V ∧ r ≤ V.length := by
  by_contra! fail
  have bound : Sec72.Bnd c r a := fun V v h => fail V v h
  have := pair_count bound (fun bad => by have := bound _ (List.infix_refl _) bad;omega) fx gx
  omega

/-- A word occurring with both orientations on a cyclically reduced
period has length strictly less than half that period. -/
theorem inverse_intersection (hc : Selection.Root T k c)
    (fx : FracPower c X) (gx : FracPower (invRev c) X) :
    2*X.length < c.length := by
  by_contra! long
  have pos := hc.prim.length_pos
  let V := X.take c.length
  have len : V.length = min c.length X.length := by unfold V;rw [List.length_take]
  have sub : V <:+: X := (List.take_prefix _ _).isInfix
  obtain ⟨r,rx⟩ := (Sec72.fracPower_infix fx sub).letters
  have back := fracPower_invRev (Sec72.fracPower_infix gx sub)
  rw [FreeGroup.invRev_invRev] at back
  obtain ⟨s,sx⟩ := back.letters
  let v := c.length - r%c.length + s
  have shift : ∀ i, pw c (r+(v%c.length+i)) = pw c (s+i) := by
    intro i
    have lt := Nat.mod_lt r pos
    have e : r%c.length+v = s+c.length := by unfold v;omega
    unfold pw
    have ee : (r+v%c.length)%c.length = s%c.length := by
      rw [Nat.add_mod_mod,← Nat.mod_add_mod r c.length v,e,Nat.add_mod_right]
    rw [← Nat.add_assoc,← Nat.mod_add_mod (r+v%c.length) c.length i,ee,Nat.mod_add_mod]
  have adj : L515.CycRed TowerGlue.linv c := by
    rintro j x y hx hy rfl
    exact S72.not_reduced_adj hx hy hc.red
  have red := L515.PwRed.of_cycRed adj
  have someAt : ∀ j, ∃ x, pw c j = some x := fun j => ⟨_,L515.pw_eq_some pos j⟩
  refine lemma_5_14 (Option.map TowerGlue.linv) (fun i => pw c (r+i))
    c.length V.length (v%c.length) ?_ (by omega) (by omega) (by omega) ?_ ?_
    (by have := Nat.mod_lt v pos;omega) ?_
  · intro i _ bad
    obtain ⟨x,hx⟩ := someAt (r+i)
    rw [hx,Option.map_some] at bad
    exact TowerGlue.linv_ne x (Option.some.inj bad)
  · intro i _
    rw [← Nat.add_assoc,pw_add_length]
  · intro i _ bad
    obtain ⟨x,hx⟩ := someAt (r+i)
    obtain ⟨y,hy⟩ := someAt (r+i+1)
    rw [← Nat.add_assoc,hx,hy,Option.map_some] at bad
    exact red (r+i) x y hx hy (Option.some.inj bad)
  intro i hi
  rw [shift,← sx i (by rwa [FreeGroup.invRev_length]),← rx _ (by omega),← TowerGlue.winv_linv]
  unfold winv
  rw [List.getElem?_map,List.getElem?_reverse hi]

theorem one_direction (one : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (hit : ten a <:+: Z)
    (hc : Selection.Root T k c) (fx : FracPower a X) (gx : FracPower c X)
    (fy : FracPower a (invRev Y)) (gy : FracPower c Y)
    (long : 22*c.length ≤ X.length) (wide : c.length < Y.length)
    (hb : Selection.Root T k b) (read : FracPower b a) : False := by
  have pos := hc.prim.length_pos
  have short := splice_overlap one (D:=withRoots T) rfl ha.1 ha.2.2 old hit
    ((Selection.root_iff one).mpr hc) fx gx
  obtain ⟨D,sub,fc,deep⟩ := long_inside (r:=11*c.length) (by omega) fx gx (by omega) (by omega)
  have fd := Sec72.fracPower_infix read sub
  have size : b.length < 10*c.length := by
    by_contra! bad
    obtain ⟨j,pre⟩ := S44.rot_pow_prefix (k:=10) hc.prim.length_pos fc (by omega)
    have part := Sec72.fracPower_infix fd pre.isInfix
    obtain ⟨u,s⟩ := S41.fracPower_cycle part (by rw [length_flatten_replicate,List.length_rotate];omega)
    exact (hc.rotate one le_rfl j).excludes hb ⟨u,s.isInfix⟩
  obtain ⟨j,rfl⟩ := common_frac_power hc.prim hb.prim fc fd (by omega)
  have fa := S44b.frac_of_rotate j read
  obtain ⟨E,subE,neg,high⟩ := long_inside (r:=(c.length+1)/2) (by omega) fy (fracPower_invRev gy)
    (by rw [FreeGroup.invRev_length];omega) (by omega)
  have plus := Sec72.fracPower_infix fa subE
  have := inverse_intersection hc plus neg
  omega

theorem Opposed.impossible_line (opp : Opposed T a) (one : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (hit : ten a <:+: Z) (hb : Selection.Root T k b)
    (read : FracPower b a) : False := by
  obtain ⟨c,X,Y,hc,gx,gy,fx,fy,l,r,total⟩ := opp
  by_cases long : 22*c.length ≤ X.length
  · exact one_direction one ha old hit hc fx gx fy gy long r hb read
  have inv : FracPower a (invRev (invRev X)) := by rw [FreeGroup.invRev_invRev];exact fx
  exact one_direction one ha old hit (hc.inverse le_rfl) fy (fracPower_invRev gy)
    inv (fracPower_invRev gx) (by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega)
    (by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega) hb read

#print axioms Opposed.impossible_line
end Burnside253.Paths.WindowTurn
end

-- Burnside253/StrongGate
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {F H R a S X Y C W b P V Q : Wd m}

private theorem split7 (P Q : Wd m) : ∃ L I R, P = L++I ∧ Q=invRev I++R ∧
    ∀ c X Y, L=X++[c] → R=invRev [c]++Y → False := by
  by_cases step : ∃ c X Y, P=X++[c] ∧ Q=invRev [c]++Y
  · obtain ⟨c,X,Y,rfl,rfl⟩ := step
    obtain ⟨L,I,R,h,g,test⟩ := split7 X Y
    exact ⟨L,I++[c],R,by rw [h,List.append_assoc],by rw [FreeGroup.invRev_append,g,List.append_assoc],test⟩
  exact ⟨P,[],Q,by simp,by simp [invRev], fun c X Y u v => step ⟨c,X,Y,u,v⟩⟩
termination_by P.length
decreasing_by simp_all only [List.length_append,List.length_singleton];omega

private theorem attach7 {J U Z : Wd m} (fv : 0 < V.length) (fj : 0 < J.length)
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

theorem RecoverArm.no_seven (h : RecoverArm T (F++H++R) (F++C) W b)
    (ready : Ready T (withRoots T) F H R a S)
    (sub : C++W <+: (List.replicate n a).flatten)
    (large : 113*a.length < C.length+W.length)
    (hb : Selection.Root T k b) (lt : a.length < b.length)
    (a1 : 8*a.length < W.length) (wide : b.length ≤ W.length) (largeQ : 4*a.length ≤ b.length)
    (sh : H.length ≤ 95*a.length)
    (back : ∀ {F V J K U : Wd m}, FracPower a V → 7*a.length < V.length →
      FracPower (invRev a) J → 4*a.length ≤ J.length →
      F++V++K ∈ T.Can k → invRev K++(J++U) ∈ T.Can k →
      (∀ c X Y, F++V=X++[c] → J++U=invRev [c]++Y → False) →
      F++V.take 1 <+: T.can k ((F++V++K)++(invRev K++(J++U)))) : False := by
  obtain ⟨K,J,U,old,other,pow,wide,eq⟩ := h
  obtain ⟨L,I,J',c,j,test⟩ := split7 C J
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
  have fJ : FracPower b (invRev J'++(I++W)) := by
    rw [j,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc] at pow
    exact pow
  have piece := cycle_prior fJ pf (by rw [List.length_append];omega) (by omega)
  have e : J'.take b.length ++ (J'.drop b.length ++ U) = J'++U := by
    rw [←List.append_assoc,List.take_append_drop]
  have len : 4*a.length ≤ (J'.take b.length).length := by rw [List.length_take];omega
  have ban := attach7 (F:=F) (U:=U) (by omega) (by omega) test
  rw [←e] at ban other
  have before := back pv (by omega) piece len old other ban
  rw [e] at before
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


theorem RecoverArm.no_five_sharp (h : RecoverArm T (F++H++R) (F++C) W b)
    (ready : Ready T (withRoots T) F H R a S)
    (sub : C++W <+: (List.replicate n a).flatten)
    (large : 110*a.length < C.length+W.length)
    (hb : Selection.Root T k b) (lt : a.length < b.length)
    (a1 : 8*a.length < W.length)
    (sh : H.length+16*a.length < C.length+W.length)
    (back : ∀ {F V J K U : Wd m}, FracPower a V → 8*a.length < V.length →
      FracPower (invRev b) J → 9*b.length ≤ J.length →
      F++V++K ∈ T.Can k → invRev K++(J++U) ∈ T.Can k →
      (∀ c X Y, F++V=X++[c] → J++U=invRev [c]++Y → False) →
      F++V.take (3*a.length+1) <+: T.can k ((F++V++K)++(invRev K++(J++U)))) : False := by
  obtain ⟨K,J,U,old,other,pow,wide,eq⟩ := h
  obtain ⟨L,I,J',c,j,test⟩ := split7 C J
  have fis : I++W <:+: C++W := by rw [c,List.append_assoc];exact List.infix_append_right
  have pf : FracPower a (I++W) := ⟨n,fis.trans sub.isInfix⟩
  have pg := Sec72.fracPower_infix pow (show I++W <:+: invRev J++W by
    rw [j,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc];exact List.infix_append_right)
  have cap := near_limit ready.pos ready.root hb lt pf pg
  rw [List.length_append] at cap
  rw [j,List.length_append,FreeGroup.invRev_length] at wide
  rw [c,List.length_append] at large sh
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
  have ban := attach7 (F:=F) (U:=U) (by omega) (by omega) test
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


#print axioms RecoverArm.no_seven
end Burnside253.Paths.WindowTurn
end

-- Burnside253/StrongFirst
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
theorem RecoverArm.dense_four [Stable T] (six : Splice6 T) (lb : 191 ≤ n) (odd : n%2=1)
    (sel : Selection.UpTo T k) (pos : 0 < k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    {F H R S : Wd m}
    (h : RecoverArm T' (F++H++R) (F++C) W b)
    (ready : Ready T' (withRoots T') F H R a S)
    (sub : C++W <+: (List.replicate n a).flatten)
    (large : 110*a.length < C.length+W.length)
    (hb : Selection.Root T' (k+1) b) (lt : a.length < b.length)
    (fr : FracPower b W) (wide : 8*a.length < W.length) (wideQ : b.length ≤ W.length) (largeQ : 4*a.length ≤ b.length)
    (sh : H.length+16*a.length < C.length+W.length) :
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
  apply h.no_five_sharp ready sub large hb lt wide sh
  have fw : FracPower a W := ⟨n,List.infix_append_right.trans sub.isInfix⟩

  have q2 : QuietPowers T b 72 :=
    fun _ hc _ => count_next one na old hit q1 hb.prim fw fr wideQ (by omega) hc
  intro G V J K U fv size fj deep x y no
  rw [can] at x y
  have band := quiet_band lb na za hit nb yb occ q1 q2 fv size fj deep x y no
  rw [near_rule lb odd sel pos can rels]
  have result := held_normal (G:=[]) lb odd six sel pos na za hit fv size
    (by rw [List.append_nil];exact x) y (by rw [List.append_nil];exact no) (quiet_to37 q1)
    (by rw [List.append_nil];exact band)
  rwa [List.append_nil] at result

set_option maxHeartbeats 1200000 in
theorem RecoverArm.force_opposed [Stable T] (six : Splice6 T) (lb : 191 ≤ n) (odd : n%2=1)
    (sel : Selection.UpTo T k) (pos : 0 < k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    {F H R S : Wd m}
    (h : RecoverArm T' (F++H++R) (F++C) W b)
    (ready : Ready T' (withRoots T') F H R a S)
    (sub : C++W <+: (List.replicate n a).flatten)
    (large : 113*a.length < C.length+W.length)
    (hb : Selection.Root T' (k+1) b) (lt : a.length < b.length)
    (fr : FracPower b W) (wide : 8*a.length < W.length) (wideQ : b.length ≤ W.length) (largeQ : 4*a.length ≤ b.length)
    (sh : H.length ≤ 95*a.length) :
    Opposed T a := by
  letI : Splice6 T := six
  by_contra none
  have one : 1 ≤ n := by omega
  have thick := h.dense_four six lb odd sel pos can rels ready sub (by omega) hb lt fr wide wideQ largeQ (by omega)
  have ha := ready.root
  have na : NewFree T a := ⟨ha.prim,ha.red,fun j hj => by rw [←rels j hj];exact ha.fresh j hj⟩
  obtain ⟨Z,za,hit⟩ := ha.short one
  rw [can] at za
  apply h.no_seven ready sub large hb lt wide wideQ largeQ sh
  intro G V J K U fv size fj deep x y no
  rw [can] at x y
  have band := opposed_band (Stable.mix (T:=T)) odd lb na za hit none fv size fj deep x y no
  rw [near_rule lb odd sel pos can rels]
  exact dense_band lb odd six sel pos na za hit thick fv size x y no band

#print axioms RecoverArm.force_opposed
end Burnside253.Paths.WindowTurn
end

-- Burnside253/StrongCap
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

open First BurnsideOdd.S71d Burnside253.Stage

def OneCap (T : TowerFull m n 10 0 (k : ℕ∞)) (a : Wd m) : Prop :=
  ∀ {I L R P Q : Wd m}, a <+: I → L++I++R ∈ T.Can k → P++I++Q ∈ T.Can k →
      FreeGroup.mk (L++I++Q) ∉ relN T.Rel k

theorem Opposed.single [Stable T] [Splice6 T] (lb : 191 ≤ n) (sel : Selection.UpTo T k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    (ha : Selection.Root T' (k+1) a) (opp : Opposed T a) : OneCap T' a := by
  intro I L R P Q root x y
  have one : 1 ≤ n := by omega
  have na : NewFree T a := ⟨ha.prim,ha.red,fun j hj => by rw [←rels j hj];exact ha.fresh j hj⟩
  obtain ⟨Z,za,hit⟩ := ha.short one
  rw [can] at za
  have old := (TailChart.fixed_strip (by omega) za).1
  have thick : ¬QuietPowers T a 36 := by
    intro quiet
    obtain ⟨c,X,Y,hc,gx,gy,fx,fy,l,r,total⟩ := opp
    have u := quiet ((Selection.root_iff one).mpr hc) fx gx
    have v := quiet ((Selection.root_iff one).mpr (hc.inverse le_rfl)) fy (fracPower_invRev gy)
    rw [FreeGroup.invRev_length,FreeGroup.invRev_length] at v
    omega
  obtain ⟨c,hc,inside⟩ := dense_visible lb na za hit thick 0
  rw [List.rotate_zero] at inside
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
      exact opp.impossible_line one na old hit ((Selection.root_iff one).mp hz)
        (Sec72.fracPower_infix fi root.isInfix)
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
  have width := root.length_le
  have := ha.prim.length_pos;omega

def NarrowFork (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop :=
  ∀ {F H R a S C W b : Wd m},
    Ready T (withRoots T) F H R a S →
    C++W <+: (List.replicate n a).flatten → 113*a.length < C.length+W.length →
    Selection.Root T k b → a.length < b.length → FracPower b W →
    RecoverArm T (F++H++R) (F++C) W b → H.length ≤ 95*a.length →
    8*a.length < W.length → b.length ≤ W.length → OneCap T a

theorem NarrowFork.seed {U : TowerFull m n 10 0 ((1 : ℕ) : ℕ∞)}
    (_one : 1 ≤ n) (hs : U.toTower.RelSpecUpTo 1)
    (nf : ∀ W, W ∈ U.Can 1 ↔ NF n W) : NarrowFork U := by
  intro F H R₀ a S C W b ready _ _ _ _ _ _ _ _ _ I L R P Q root x y
  have ha := ready.root
  have width := root.length_le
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

theorem NarrowFork.promote [Stable T] (six : Splice6 T) (lb : 191 ≤ n) (odd : n%2=1)
    (sel : Selection.UpTo T k) (pos : 0 < k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j) :
    NarrowFork T' := by
  intro F H R a S C W b ready sub large hb lt fr h sh wide wideQ
  have ha := ready.root
  have fw : FracPower a W := ⟨n,List.infix_append_right.trans sub.isInfix⟩
  obtain ⟨r,x⟩ := (frac_iff ha.prim [] W []).mp fw
  obtain ⟨s,y⟩ := (frac_iff hb.prim [] W []).mp fr
  have cx : (nextRoots T' ready.pos).family.current (lineOf a ha.prim r) := ⟨_,ha,r,rfl⟩
  have cy : (nextRoots T' ready.pos).family.current (lineOf b hb.prim s) := ⟨_,hb,s,rfl⟩
  have diff : lineOf a ha.prim r ≠ lineOf b hb.prim s := fun e =>
    lt.ne (congrArg Line.p e)
  have mt := x.common y le_rfl le_rfl le_rfl le_rfl
  rw [Nat.add_sub_cancel_left,List.length_nil] at mt
  have z : W.length < a.length + b.length := (overlap cx cy diff mt).2.1
  have opp := h.force_opposed six lb odd sel pos can rels ready sub large hb lt fr wide wideQ (by omega) sh
  intro I L R₀ P Q root x y
  exact opp.single lb sel can rels ha root x y

#print axioms NarrowFork.seed
#print axioms NarrowFork.promote
end Burnside253.Paths.WindowTurn
end
