module
public import LateBand
public import PriceArms
public import Stage19
public import Stage20
public import Stage21
public import Stage23
public import Stage24
public import Stage27
public import Stage30

@[expose] public section

-- Burnside253/FastRank
section
-- SPDX-License-Identifier: GPL-3.0-only






namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action Track First BurnsideOdd.S71d Burnside253.Stage
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Decided (fixedWords)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}

theorem mix_seed (hn : 3 ≤ n) (ho : n%2=1) :
    ∃ U : TowerFull 2 n 10 0 ((1 : ℕ) : ℕ∞), Selection.UpTo U 1 ∧ Mix U := by
  obtain ⟨U,hs,_,_,_,nf⟩ := First.initial (m := 2) hn ho (by decide : 5 ≤ 10) _
    (towerZeroTriv_decTriv n 10 (by decide))
  refine ⟨U,⟨fun _ => hs 1 le_rfl, fun j hj h => False.elim (by omega)⟩,?_⟩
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

theorem Mix.promote (mix : Mix T) (lb : 191 ≤ n) (ho : n%2=1)
    (_hs : Selection.UpTo T k) (_hk : 0 < k)
    {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)}
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j) : Mix T' := by
  intro a Z L R P Q pa ca fresh old ten x y
  rw [can] at old x y
  have ha : NewFree T a := ⟨pa,ca,fun j hj => by rw [← rels j hj];exact fresh j hj⟩
  have x0 := TailChart.fixed_strip (by omega) x
  have y0 := TailChart.fixed_strip (by omega) y
  have z0 := (TailChart.fixed_strip (by omega) old).1
  have z1 := x0.1
  have z2 := y0.1
  obtain ⟨b,hb,cyc,_⟩ := ha.hidden_root (by omega) z0 ten
  have cyc2 := cyc.infix_double
  rw [←S41.pow_two] at cyc2
  obtain ⟨I,J,splice⟩ := cyc2
  have oldcan : joinAt a 2 L Q ∈ T.Can k := by
    have eq (A B : Wd m) : joinAt a 2 A B = (A++I)++(List.replicate 10 b).flatten++(J++B) := by
      rw [joinAt,←splice];simp only [List.append_assoc,Paths.ten]
    rw [eq] at z1 z2 ⊢
    exact T.ih11 k le_rfl b _ _ _ _ hb.prim hb.red hb.fresh z1 z2 10 le_rfl
  have fit : Fits (roots (withRoots T) n) (n+44) (joinAt a 2 L Q) := by
    intro b hb V sub fv
    unfold joinAt at sub
    rcases List.infix_append_iff.mp sub with fst | snd | ⟨Y,Z,rfl,hy,hz⟩
    · exact x0.2 _ hb _ (fst.trans List.infix_append_left) fv
    · exact y0.2 _ hb _ (snd.trans List.infix_append_right) fv
    have tail := List.suffix_append L (List.replicate 2 a).flatten
    have le : Y.length ≤ (List.replicate 2 a).flatten.length := by
      by_contra! lt
      have cross := List.suffix_of_suffix_length_le tail hy lt.le
      have bad := splice_overlap (by omega) (D:=withRoots T) rfl pa ha.2.2 z0 ten hb
        (show FracPower a (List.replicate 2 a).flatten from ⟨2,List.infix_rfl⟩)
        (Sec72.fracPower_infix fv (cross.isInfix.trans List.infix_append_left))
      rw [length_flatten_replicate] at bad
      omega
    have suf := List.suffix_of_suffix_length_le hy tail le
    have sub : Y++Z <:+: (List.replicate 2 a).flatten++Q :=
      List.infix_append_iff.mpr (.inr (.inr ⟨Y,Z,rfl,suf,hz⟩))
    apply y0.2 _ hb _ _ fv
    rw [joinAt,List.append_assoc]
    exact sub.trans List.infix_append_right
  rw [same_kernel rels]
  apply Bridge.subword (by omega) rfl _hs (widen (p:=44) ⟨oldcan,fit⟩ (by decide)) (List.infix_refl _)
  intro e
  have sz := congrArg List.length e
  simp only [joinAt,List.length_append,length_flatten_replicate,List.length_nil] at sz
  have := pa.length_pos;omega


theorem six_seed (hn : 3 ≤ n) (ho : n%2=1) :
    ∃ U : TowerFull 2 n 10 0 ((1 : ℕ) : ℕ∞), Selection.UpTo U 1 ∧ Mix U ∧ Splice6 U := by
  obtain ⟨U,hs,_,_,_,nf⟩ := First.initial (m := 2) hn ho (by decide : 5 ≤ 10) _
    (towerZeroTriv_decTriv n 10 (by decide))
  refine ⟨U,⟨fun _ => hs 1 le_rfl, fun j hj h => False.elim (by omega)⟩,?_⟩
  constructor
  · intro a Z L R P Q pa ca fresh _ _ x y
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

theorem Splice6.promote [Burnside253.Paths.Hub.Stable T] (mix : Splice6 T) (lb : 191 ≤ n) (ho : n%2=1)
    (_hs : Selection.UpTo T k) (_hk : 0 < k)
    {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)}
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j) : Splice6 T' := by
  constructor
  intro a Z L R P Q pa ca fresh old ten x y
  rw [can] at old x y ⊢
  have ha : NewFree T a := ⟨pa,ca,fun j hj => by rw [← rels j hj];exact fresh j hj⟩
  exact mix.fixed lb ha old ten x y

theorem via_six (lb : 191 ≤ n) (ho : n%2=1)
    (prod : ∀ (j : ℕ) (T : TowerFull 2 n 10 0 ((j+1 : ℕ) : ℕ∞)),
      Selection.UpTo T (j+1) → Mix T → Splice6 T → IH10At lb T) :
    Infinite (Burnside 2 n) := by
  obtain ⟨U,h,hu⟩ := six_seed (by omega) ho
  have par : Step.Parameters n ((n+83)/2) ((n-83)/2) := by constructor <;> omega
  refine infinite_of_next par (fun _ T => Mix T ∧ Splice6 T) ⟨U,h,hu⟩ ?_
  intro j u
  have hs := u.2.1
  obtain ⟨hmix,six⟩ := u.2.2
  letI : Stable u.1 := ⟨hmix,lb,ho,hs,by omega⟩
  letI : Splice6 u.1 := six
  have local_ok := (products_local_iff lb ho hs (by omega) (.inl hmix)).mp
    ((products_iff_ih10 lb ho hs (by omega)).mpr (prod j u.1 hs hmix six))
  rw [Decided.fixed_eq227 lb ho hs (by omega)] at local_ok
  obtain ⟨dec,d⟩ := (Decided.full_iff227 lb ho hs (by omega)).mp local_ok
  let D := {Decided.data227 lb u.1 with dec := dec}
  have inp : Step.Input u.1 D ((n+83)/2) := Inside.input_of_rows par _ _ d
  refine ⟨D,inp,hmix.promote lb ho hs (by omega) ?_ ?_,six.promote lb ho hs (by omega) ?_ ?_⟩
  · change (setData u.1 D).Can (j+1+1) = _
    rw [setData_Can_succ, Decided.fixed_eq227 lb ho hs (by omega)]
    rfl
  · intro i hi
    change (setData u.1 D).Rel i = _
    by_cases eq : i = j+1+1
    · subst i
      rw [setData_rel_succ,setData_rel_succ]
      rfl
    rw [setData_rel_of_le u.1 D (by omega),setData_rel_of_le u.1 (withRoots u.1) (by omega)]
  · change (setData u.1 D).Can (j+1+1) = _
    rw [setData_Can_succ, Decided.fixed_eq227 lb ho hs (by omega)]
    rfl
  · intro i hi
    change (setData u.1 D).Rel i = _
    by_cases eq : i = j+1+1
    · subst i
      rw [setData_rel_succ,setData_rel_succ]
      rfl
    rw [setData_rel_of_le u.1 D (by omega),setData_rel_of_le u.1 (withRoots u.1) (by omega)]
#print axioms via_six
end Burnside253.Paths.Hub
end

-- Burnside253/TerminalCore
section
-- SPDX-License-Identifier: GPL-3.0-only




namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Decided (fixedWords)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)} {hn : 1 ≤ n}
    {L P Q Z R X D E a b c U V M G F W Y J K I : Wd m}

theorem terminal_reverse (z : Z ∈ T.Can k) (e : T.can k (X++Z)=Y) :
    T.can k (invRev Y++X)=invRev Z := by
  have mem : Y ∈ T.Can k := by rw [←e];exact T.toTower.can_mem k le_rfl _
  have y := (T.toTower.cls_eq_iff le_rfl).mpr (e.trans (T.ih6 k le_rfl _ mem).symm)
  rw [Tower.cls_append] at y
  apply T.toTower.can_eq_of_cls_mem le_rfl (T.invRev_mem_can le_rfl z)
  rw [Tower.cls_append,Tower.cls_invRev,←y,Tower.cls_invRev]
  group

theorem terminal_miss (pos : 0<E.length)
    (none : ∀ P, P <+: E → P <+: invRev K → P.length=0) :
    ∀ c A B, invRev G++invRev E=A++[c] → invRev K=invRev [c]++B → False := by
  intro c A B e f
  have pre := prefix_invRev_of_suffix (show [c] <:+ invRev G++invRev E from ⟨A,e.symm⟩)
  rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,FreeGroup.invRev_invRev] at pre
  have len : (invRev [c]).length=1 := by rw [FreeGroup.invRev_length];rfl
  have := none (invRev [c]) (List.prefix_of_prefix_length_le pre (List.prefix_append _ _) (by omega))
    ⟨B,f.symm⟩
  omega

theorem turn_right (stop : ∀ P, P <:+ D → P <:+ Z → P.length ≤ G.length)
    (hit : ReachesLeft (invRev Z) (invRev D) (invRev G)) : False := by
  obtain ⟨P,⟨A,e⟩,⟨B,f⟩,size⟩ := hit
  have s := congrArg invRev e
  have t := congrArg invRev f
  rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev] at s t
  have := stop _ ⟨_,t⟩ ⟨_,s⟩
  rw [FreeGroup.invRev_length] at this size
  omega

end Burnside253.Paths.WindowTurn
end

-- Burnside253/ResidueSeed
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open First BurnsideOdd.S71d Burnside253.Stage
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
section
variable {F H R a S C W b V : Wd m}

private theorem split_seed (P Q : Wd m) : ∃ L I R, P = L++I ∧ Q=invRev I++R ∧
    ∀ c X Y, L=X++[c] → R=invRev [c]++Y → False := by
  by_cases step : ∃ c X Y, P=X++[c] ∧ Q=invRev [c]++Y
  · obtain ⟨c,X,Y,rfl,rfl⟩ := step
    obtain ⟨L,I,R,h,g,test⟩ := split_seed X Y
    exact ⟨L,I++[c],R,by rw [h,List.append_assoc],by rw [FreeGroup.invRev_append,g,List.append_assoc],test⟩
  exact ⟨P,[],Q,by simp,by simp [invRev], fun c X Y u v => step ⟨c,X,Y,u,v⟩⟩
termination_by P.length
decreasing_by simp_all only [List.length_append,List.length_singleton];omega

private theorem attach_seed {J U Z : Wd m} (fv : 0 < V.length) (fj : 0 < J.length)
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

private theorem RecoverArm.restored_five (h : RecoverArm T (F++H++R) (F++C) W b)
    (ready : Ready T (withRoots T) F H R a S)
    (sub : C++W <+: (List.replicate n a).flatten)
    (large : H.length+16*a.length < C.length+W.length)
    (hb : Selection.Root T k b) (lt : a.length < b.length)
    (back : ∀ {F V J K U : Wd m}, FracPower a V → 5*a.length < V.length →
      F++V++K ∈ T.Can k → invRev K++(J++U) ∈ T.Can k →
      (∀ c X Y, F++V=X++[c] → J++U=invRev [c]++Y → False) →
      F++V.take 1 <+: T.can k ((F++V++K)++(invRev K++(J++U)))) : False := by
  obtain ⟨K,J,U,old,other,pow,wide,eq⟩ := h
  obtain ⟨L,I,J',c,j,test⟩ := split_seed C J
  have fis : I++W <:+: C++W := by rw [c,List.append_assoc];exact List.infix_append_right
  have pf : FracPower a (I++W) := ⟨n,fis.trans sub.isInfix⟩
  have pg := Sec72.fracPower_infix pow (show I++W <:+: invRev J++W by
    rw [j,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc];exact List.infix_append_right)
  have cap := (double_read_zero ready.pos ready.root hb lt.ne pf pg).1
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
  let T₀ := I++W++invRev K
  have eL : F++C++W++invRev K = F++H++V++T₀ := by simp only [T₀,c,←hv,List.append_assoc]
  have eR : K++invRev W++(J++U) = invRev T₀++(J'++U) := by
    simp only [T₀,j,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
  rw [eL,eR] at eq
  rw [eL] at old
  rw [eR] at other
  rw [←hv] at test
  have ban := attach_seed (F:=F) (U:=U) (by omega) (by omega) test
  have before := back pv (by omega) old other ban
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


end

private theorem seed_first {U : TowerFull m n 10 0 ((1 : ℕ) : ℕ∞)} (hn : 191 ≤ n) (ho : n%2=1)
    (hs : U.toTower.RelSpecUpTo 1)
    (fix : ∀ W, U.can 1 W = can1 n W) (nf : ∀ W, W ∈ U.Can 1 ↔ NF n W)
    {G X J K a : Wd m} (ha : Selection.Root U 1 a)
    (fx : FracPower a X) (gx : 5*a.length < X.length)
    (xx : G++X++K ∈ U.Can 1) (yy : invRev K++J ∈ U.Can 1)
    (no : ∀ c P Q, G++X=P++[c] → J=invRev [c]++Q → False) :
    G++X.take 1 <+: U.can 1 ((G++X++K)++(invRev K++J)) := by
  obtain ⟨A,aspec,_,_,aeq,anf⟩ := First.initial (m:=m) (by omega : 3 ≤ n) ho
    (by decide : 5 ≤ 5) _ (towerZeroTriv_decTriv n 5 (by decide))
  obtain ⟨L,D₁,D₂,D₃,E,tri,front,_,word⟩ := A.toTower.ih10_step le_rfl
    ((anf _).mpr ((nf _).mp xx)) ((anf _).mpr ((nf _).mp yy)) no
  rw [fix,←aeq,word]
  have kept : G++X.take 1 <+: G++X := ⟨X.drop 1,by rw [List.append_assoc,List.take_append_drop]⟩
  have l : L <+: G++X := ⟨D₁,front.symm⟩
  suffices h : (G++X.take 1).length ≤ L.length from
    (List.prefix_of_prefix_length_le kept l h).trans
      ((List.prefix_append _ _).trans (List.prefix_append _ _))
  by_contra! fail
  rw [List.length_append,List.length_take] at fail
  have sz := congrArg List.length front
  rw [List.length_append,List.length_append] at sz
  have inc := List.suffix_of_suffix_length_le (List.suffix_append G X)
    (show D₁ <:+ G++X from ⟨L,front.symm⟩) (by omega)
  obtain ⟨j,pre⟩ := S44.rot_pow_prefix (k:=5) ha.prim.length_pos fx (by omega)
  have ra := ha.rotate (by omega) le_rfl j
  apply tri.1.2 _ ra.prim _ (pre.isInfix.trans inc.isInfix)
  intro i lo hi
  have eq : i=1 := by omega
  subst i
  rw [(aspec 1 le_rfl).1 rfl]
  have v := ra.fresh 1 le_rfl
  rwa [(hs 1 le_rfl).1 rfl] at v

/-- At the first level the very same normal forms can be built with
parameter five.  This proves the required prefix statement directly. -/
theorem NearPay.seed {U : TowerFull m n 10 0 ((1 : ℕ) : ℕ∞)} (hn : 191 ≤ n) (ho : n%2=1)
    (hs : U.toTower.RelSpecUpTo 1) (_mix : Mix U)
    (fix : ∀ W, U.can 1 W = can1 n W) (nf : ∀ W, W ∈ U.Can 1 ↔ NF n W) : NearPay U := by
  intro F H R a S W b B E r full first last hb lt recov wide cap ss zone
  have ha := r.root
  have part := (List.prefix_append (H++B++W) E).trans full
  rcases zone with ⟨α,large,price⟩|⟨room,_⟩
  · have short : H.length+16*a.length < (H++B).length+W.length := by
      rw [List.length_append]
      rcases price with early | ⟨X,Y,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,cut,hp,hq,hm,bad⟩
      · omega
      have ox := (r.margins8 _mix (by omega) rfl cut hp hq hm).1
      rw [Nat.mul_assoc] at bad
      omega
    apply recov.exactArm.simple.restored_five r part short hb lt
    intro G X J K Z fx gx xx yy no
    exact seed_first hn ho hs fix nf ha fx gx xx yy no
  obtain ⟨K,J,Y,old,_,_,_,_,_,⟨M,G,Z,_,_,_,z,v,eq,stop⟩,none⟩ := recov
  have pa := ha.prim.length_pos
  have back := terminal_reverse z eq
  let I := invRev (F++(H++B)++W)
  have vrev : invRev (F++(H++B)++W++E++G)=invRev G++invRev E++I := by
    rw [FreeGroup.invRev_append,FreeGroup.invRev_append,←List.append_assoc]
  have xrev : F++(H++B)++W++invRev K=invRev I++invRev K := by unfold I;rw [FreeGroup.invRev_invRev]
  have mem := U.invRev_mem_can le_rfl v
  rw [vrev] at mem
  rw [xrev] at old
  rw [vrev,xrev] at back
  have fr : FracPower a E := ⟨n,List.infix_append_right.trans full.isInfix⟩
  have seen := seed_first hn ho hs fix nf (ha.inverse le_rfl) (fracPower_invRev fr)
    (by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega) mem old (terminal_miss (by omega) none)
  rw [back] at seen
  apply turn_right (stop (by omega))
  rw [vrev]
  refine ⟨_,seen,?_,?_⟩
  · exact (show invRev G++(invRev E).take 1 <+: invRev G++invRev E from
      ⟨(invRev E).drop 1,by rw [List.append_assoc,List.take_append_drop]⟩).trans (List.prefix_append _ _)
  simp only [List.length_append,List.length_take,FreeGroup.invRev_length];omega

#print axioms NearPay.seed
end Burnside253.Paths.WindowTurn
end

-- Burnside253/StrongMargin
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {F H R a S X Y C W b P V Q J I : Wd m}

private theorem single_mark (r : Ready T (withRoots T) F H R a S)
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
theorem OneCap.margins (h : OneCap T a) (mix : Mix T) (lb : 191 ≤ n)
    {L' d₁ d₂ d₃ e₁ e₂ e₃ R' : Wd m}
    (r : Ready T (withRoots T) F H R a S)
    (cut : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 F R (invRev S) L' d₁ d₂ d₃ V e₁ e₂ e₃ R')
    (hp : L'++d₃=X++P) (hq : e₃++R'=Q++Y)
    (hm : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc X (P++V++Q) Y) :
    P.length < d₂.length+a.length := by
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
  have root : a <+: I := List.prefix_of_prefix_length_le (by
    have := S41.pow_prefix_pow a r.pos
    rwa [S41.pow_one] at this) ip (by omega)
  have corr : Corresponds T (withRoots T) F R S X (P++V++Q) Y :=
    ⟨hm,_,_,_,_,_,_,_,_,_,_,_,cut,hp,hq,rfl⟩
  have old : X++(P++V++Q)++Y ∈ T.Can k := by
    rw [←corr.result];exact T.toTower.can_mem _ le_rfl _
  have eqz : invRev I=Z := FreeGroup.invRev_invRev
  have mark : X++invRev I++(d₂++V++Q++Y) ∈ T.Can k := by
    rw [←hZ] at old
    simpa only [eqz,List.append_assoc] using old
  refine single_mark r ih mark (h root) ?_
  have ass : (setData T (withRoots T)).toTower.cls k F *
      (setData T (withRoots T)).toTower.cls k d₂ =
      (setData T (withRoots T)).toTower.cls k (X++P) := by
    have et := (setData T (withRoots T)).toTower.triAt_cls (i:=k) cut.triD
    rw [←hp,cut.hL,Tower.cls_append,Tower.cls_append,←et,mul_assoc]
  rw [←hZ,←List.append_assoc,Tower.cls_append] at ass
  rw [eqz]
  exact mul_right_cancel ass
#print axioms OneCap.margins
end Burnside253.Paths.WindowTurn
end

-- Burnside253/ResidueTail
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open First BurnsideOdd.S71d Burnside253.Stage
open Decided (fixedWords)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)}
    {a b c P R X Y Z I : Wd m}

/-- The shorter prefix contains the initial nonperiodic part and two
complete copies of the period of the remaining text. -/
def TailCopies (a I : Wd m) : Prop :=
  ∃ P R Z : Wd m, a=P++R ∧ 0<Z.length ∧ FracPower Z R ∧ Z++Z <+: R ∧
    P++Z++Z <+: I

private theorem short_power {R : Wd m} {d : ℕ}
    (pos : 0 < d) (wide : 2*d ≤ R.length)
    (period : ∀ i, i+d<R.length → R[i+d]? = R[i]?) :
    ∃ Z : Wd m, Z.length=d ∧ FracPower Z R ∧ Z++Z <+: R := by
  let Z := R.take d
  have len : Z.length=d := by unfold Z;rw [List.length_take];omega
  have letters (i : ℕ) (hi : i<R.length) : R[i]? = pw Z i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases small : i<d
      · rw [pw_of_lt (by omega)]
        exact (List.getElem?_take_of_lt small).symm
      have eq : i-d+Z.length=i := by omega
      rw [←eq,pw_add_length,len,period _ (by omega),ih _ (by omega) (by omega)]
  have pref := prefix_pow_of_letters (show 0 < Z.length by omega) letters
  refine ⟨Z,len,⟨R.length,pref.isInfix⟩,?_⟩
  rw [←S41.pow_two]
  exact List.prefix_of_prefix_length_le (TowerFull.pow_prefix_le (by omega : 2 ≤ R.length)) pref
    (by rw [length_flatten_replicate];omega)

/-- A reading of length over eleven periods minus the initial offset
identifies a shorter period on the entire tail of the first period. -/
theorem overlap_tail {C W : Wd m} {t m₀ : ℕ}
    (sub : C++W <+: (List.replicate n a).flatten)
    (fr : FracPower b W) (size : C.length=m₀*a.length+t)
    (wide : 11*a.length < W.length+t)
    (short : b.length < 10*a.length) (over : W.length < a.length+b.length)
    (pre : I <+: a) (long : 2*t ≤ I.length) : TailCopies a I := by
  let d := 10*a.length-b.length
  have pd : 0<d := by unfold d;omega
  have td : d<t := by unfold d;omega
  have ed : b.length+d=10*a.length := by unfold d;omega
  have si := pre.length_le
  let P := a.take (t-d)
  let R := a.drop (t-d)
  have eq : P++R=a := List.take_append_drop ..
  have len : P.length=t-d := by unfold P;rw [List.length_take];omega
  have lr := congrArg List.length eq
  rw [List.length_append] at lr
  have letters (i : ℕ) (hi : i<W.length) : W[i]?=pw a (C.length+i) := by
    obtain ⟨E,e⟩ := sub
    have l := congrArg List.length e
    rw [length_flatten_replicate,List.length_append,List.length_append] at l
    rw [← L515.getElem?_pow (n:=n) (by omega),← e,List.getElem?_append_left
      (by rw [List.length_append];omega),List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left]
  have step : (m₀+10)*a.length=m₀*a.length+10*a.length := Nat.add_mul ..
  have periodic (i : ℕ) (hi : i+d<R.length) : R[i+d]?=R[i]? := by
    have f := fr.period i (by omega)
    rw [letters _ (by omega),letters _ (by omega),
      show C.length+i=t-d+(i+d)+m₀*a.length by omega,
      show C.length+(i+b.length)=t-d+i+(m₀+10)*a.length by omega,
      periodic_add_mul (pw_add_length a),periodic_add_mul (pw_add_length a),
      pw_of_lt (by omega),pw_of_lt (by omega)] at f
    unfold R
    rwa [List.getElem?_drop,List.getElem?_drop]
  obtain ⟨Z,zlen,zpow,zsq⟩ := short_power pd (by omega) periodic
  refine ⟨P,R,Z,eq.symm,by omega,zpow,zsq,?_⟩
  have inside : P++Z++Z <+: a := by
    obtain ⟨Y,ey⟩ := zsq
    exact ⟨Y,by rw [List.append_assoc P Z Z,List.append_assoc P (Z++Z),ey,eq]⟩
  exact List.prefix_of_prefix_length_le inside pre
    (by rw [List.length_append,List.length_append];omega)

private theorem carry_ten (hc : Selection.Root T k c)
    (pow : FracPower Z R) (zsq : Z++Z <+: R) (ne : 0<Z.length) (pre : P++Z++Z <+: I)
    (fx : FracPower (P++R) X) (gx : FracPower c X) (wide : 40*c.length < X.length)
    (enough : 20*c.length ≤ (P++R).length) :
    (∃ D, D <:+: I ∧ FracPower c D ∧ 10*c.length ≤ D.length) ∨
    (FracPower c (Z++Z) ∧ c.length ≤ Z.length) := by
  have pos := hc.prim.length_pos
  have pi : P <:+: I :=
    (List.infix_append_left.trans List.infix_append_left).trans pre.isInfix
  have zz : Z++Z <:+: I := by
    rw [List.append_assoc] at pre
    exact List.infix_append_right.trans pre.isInfix
  by_cases has : ∃ D, D <:+: I ∧ FracPower c D ∧ 10*c.length ≤ D.length
  · exact .inl has
  obtain ⟨D,sub,fd,large⟩ := long_inside (r:=20*c.length) (by omega) fx gx (by omega) enough
  obtain ⟨V,vo,fv,limit⟩ : ∃ V, V <:+: R ∧ FracPower c V ∧ 10*c.length ≤ V.length ∧ (11*c.length ≤ V.length ∨ Z.length<5*c.length) := by
    rcases List.infix_append_iff.mp sub with dl|dr|⟨L,V,rfl,sl,sv⟩
    · exact False.elim (has ⟨D,dl.trans pi,fd,by omega⟩)
    · exact ⟨D,dr,fd,by omega,.inl (by omega)⟩
    have low : L.length < 10*c.length := by
      by_contra! bad
      exact has ⟨L,sl.isInfix.trans pi,Sec72.fracPower_infix fd List.infix_append_left,bad⟩
    rw [List.length_append] at large
    have fv := Sec72.fracPower_infix fd List.infix_append_right
    refine ⟨V,sv.isInfix,fv,by omega,.inr ?_⟩
    by_contra! bad
    let W := V.take (10*c.length)
    have lv : W.length=10*c.length := by unfold W;rw [List.length_take];omega
    have wp : W <+: V := List.take_prefix _ _
    have subW := List.prefix_of_prefix_length_le (wp.trans sv) zsq
      (by rw [List.length_append];omega)
    exact has ⟨W,subW.isInfix.trans zz,Sec72.fracPower_infix fv wp.isInfix,lv.ge⟩
  obtain ⟨limit,more⟩ := limit
  have fz := Sec72.fracPower_infix pow vo
  have short : Z.length < 10*c.length := by
    by_contra! bad
    let E := V.take (10*c.length)
    have subE : E <:+: V := (List.take_prefix _ _).isInfix
    have len : E.length=10*c.length := by unfold E;rw [List.length_take];omega
    obtain ⟨j,e⟩ := S41.fracPower_cycle (Sec72.fracPower_infix fz subE) (by omega)
    exact has ⟨E,(e.isInfix.trans (S41.rotate_infix_double _ _)).trans zz,
      Sec72.fracPower_infix fv subE,len.ge⟩
  obtain ⟨N,occ⟩ := fz
  obtain ⟨j,s,h⟩ := S72.fw_power hc.prim (List.length_pos_iff.mp ne) fv occ (by omega)
  right
  constructor
  · apply S44b.frac_of_rotate j
    refine ⟨s+s,?_⟩
    rw [flatten_replicate_add,←h]
  have len := congrArg List.length h
  rw [length_flatten_replicate,List.length_rotate] at len
  have positive : 0<s := by
    by_contra! zero
    rw [show s=0 by omega,zero_mul] at len
    omega
  exact (Nat.le_mul_of_pos_left _ positive).trans len.ge

private theorem incompatible_tail (hn : 1 ≤ n)
    (hc : Selection.Root T k c)
    (x : X <:+: I) (fx : FracPower c X) (lo : 10*c.length ≤ X.length)
    (y : Y <:+: I) (fy : FracPower (invRev c) Y) (hi : 2*c.length ≤ Y.length)
    (hb : Selection.Root T k b) (read : FracPower b I) : False := by
  have bx := Sec72.fracPower_infix read x
  have by' := Sec72.fracPower_infix read y
  have cap : b.length < 10*c.length := by
    by_contra! bad
    obtain ⟨j,pre⟩ := S44.rot_pow_prefix (k:=10) hc.prim.length_pos fx (by omega)
    have part := Sec72.fracPower_infix bx pre.isInfix
    obtain ⟨u,s⟩ := S41.fracPower_cycle part (by rw [length_flatten_replicate,List.length_rotate];omega)
    exact (hc.rotate hn le_rfl j).excludes hb ⟨u,s.isInfix⟩
  obtain ⟨D,sx,sy,len⟩ := Track.seam_factor (d:=c.length) hb.prim bx by' (by omega) (by omega) (by omega)
  have := inverse_intersection hc (Sec72.fracPower_infix fx sx) (Sec72.fracPower_infix fy sy)
  omega

theorem TailCopies.visible (short : TailCopies a I) (one : 1 ≤ n)
    (hc : Selection.Root T k c) (gx : FracPower c X) (gy : FracPower c Y)
    (fx : FracPower a X) (fy : FracPower a (invRev Y))
    (xl : 40*c.length < X.length) (yl : 40*c.length < Y.length)
    (enough : 20*c.length ≤ a.length) :
    (∃ d, Selection.Root T k d ∧ ten d <:+: I) ∧
      ∀ {b}, Selection.Root T k b → ¬ FracPower b I := by
  obtain ⟨P,R,W,rfl,ne,pow,zsq,pre⟩ := short
  have rev := hc.inverse le_rfl
  have zz : W++W <:+: I := by
    rw [List.append_assoc] at pre
    exact List.infix_append_right.trans pre.isInfix
  have l := carry_ten hc pow zsq ne pre fx gx xl enough
  have r := carry_ten rev pow zsq ne pre fy (fracPower_invRev gy)
    (by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega)
    (by rw [FreeGroup.invRev_length];omega)
  have resolve {c X Y : Wd m} (hc : Selection.Root T k c)
      (sx : X <:+: I) (cx : FracPower c X) (lx : 10*c.length ≤ X.length)
      (sy : Y <:+: I) (cy : FracPower (invRev c) Y) (ly : 2*c.length ≤ Y.length) :
      (∃ d, Selection.Root T k d ∧ ten d <:+: I) ∧
        ∀ {b}, Selection.Root T k b → ¬ FracPower b I := by
    obtain ⟨j,beg⟩ := S44.rot_pow_prefix (k:=10) hc.prim.length_pos cx lx
    exact ⟨⟨_,hc.rotate one le_rfl j,beg.isInfix.trans sx⟩,
      fun hb => incompatible_tail one hc sx cx lx sy cy ly hb⟩
  rcases l with ⟨D,sd,cd,ld⟩ | ⟨cw,sw⟩
  · rcases r with ⟨E,se,ce,le⟩ | ⟨cw,sw⟩
    · exact resolve hc sd cd ld se ce (by rw [FreeGroup.invRev_length] at le;omega)
    · exact resolve hc sd cd ld zz cw (by rw [FreeGroup.invRev_length] at sw;rw [List.length_append];omega)
  rcases r with ⟨E,se,ce,le⟩ | ⟨cw',sw'⟩
  · exact resolve rev se ce le zz (by rwa [FreeGroup.invRev_invRev])
      (by rw [FreeGroup.invRev_length,List.length_append];omega)
  have bad := inverse_intersection hc cw cw'
  rw [List.length_append] at bad
  omega

end Burnside253.Paths.WindowTurn
end

-- Burnside253/ResidueVisible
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

theorem tail_prohibits [Stable T] [Splice6 T] (lb : 191 ≤ n) (sel : Selection.UpTo T k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    (ha : Selection.Root T' (k+1) a) (tail : TailCopies a I)
    (pair : ∃ c X Y, Selection.Root T k c ∧ FracPower c X ∧ FracPower c Y ∧
      FracPower a X ∧ FracPower a (invRev Y) ∧ 40*c.length < X.length ∧ 40*c.length < Y.length)
    (x : L++I++R ∈ T'.Can (k+1)) (y : P++I++Q ∈ T'.Can (k+1)) :
    FreeGroup.mk (L++I++Q) ∉ relN T'.Rel (k+1) := by
  have one : 1 ≤ n := by omega
  have na : NewFree T a := ⟨ha.prim,ha.red,fun j hj => by rw [←rels j hj];exact ha.fresh j hj⟩
  obtain ⟨Z,za,hit⟩ := ha.short one
  rw [can] at za
  have old := (TailChart.fixed_strip (by omega) za).1
  obtain ⟨c,X,Y,hc,gx,gy,fx,fy,xl,yl⟩ := pair
  have small := splice_overlap one (D:=withRoots T) rfl na.1 na.2.2 old hit
    ((Selection.root_iff one).mpr hc) fx gx
  obtain ⟨⟨c,hc,lit⟩,off⟩ := tail.visible one hc gx gy fx fy xl yl (by omega)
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
      exact off ((Selection.root_iff one).mp hz) fi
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
  have length := lit.length_le
  rw [ten,length_flatten_replicate] at length
  have := hc.prim.length_pos
  omega

end Burnside253.Paths.WindowTurn

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {F H R a S X Y C W b P V Q J I : Wd m}

private theorem tail_mark (r : Ready T (withRoots T) F H R a S)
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

set_option maxHeartbeats 1600000 in
theorem short_tail_margin {t : ℕ} (h : OneCap T a) (mix : Mix T) (lb : 191 ≤ n)
    (shrink : ∀ {I : Wd m}, I <+: a → 2*t ≤ I.length →
      ∀ {L R P Q : Wd m}, L++I++R ∈ T.Can k → P++I++Q ∈ T.Can k →
        FreeGroup.mk (L++I++Q) ∉ relN T.Rel k)
    {L' d₁ d₂ d₃ e₁ e₂ e₃ R' : Wd m}
    (r : Ready T (withRoots T) F H R a S)
    (cut : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 F R (invRev S) L' d₁ d₂ d₃ V e₁ e₂ e₃ R')
    (hp : L'++d₃=X++P) (hq : e₃++R'=Q++Y)
    (hm : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc X (P++V++Q) Y) :
    P.length < d₂.length+2*t := by
  have bound := h.margins mix lb r cut hp hq hm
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
  have root : I <+: a := List.prefix_of_prefix_length_le ip (by
    have := S41.pow_prefix_pow a r.pos
    rwa [S41.pow_one] at this) (by omega)
  have corr : Corresponds T (withRoots T) F R S X (P++V++Q) Y :=
    ⟨hm,_,_,_,_,_,_,_,_,_,_,_,cut,hp,hq,rfl⟩
  have old : X++(P++V++Q)++Y ∈ T.Can k := by
    rw [←corr.result];exact T.toTower.can_mem _ le_rfl _
  have eqz : invRev I=Z := FreeGroup.invRev_invRev
  have mark : X++invRev I++(d₂++V++Q++Y) ∈ T.Can k := by
    rw [←hZ] at old
    simpa only [eqz,List.append_assoc] using old
  refine tail_mark r ih mark (shrink root (by omega)) ?_
  have ass : (setData T (withRoots T)).toTower.cls k F *
      (setData T (withRoots T)).toTower.cls k d₂ =
      (setData T (withRoots T)).toTower.cls k (X++P) := by
    have et := (setData T (withRoots T)).toTower.triAt_cls (i:=k) cut.triD
    rw [←hp,cut.hL,Tower.cls_append,Tower.cls_append,←et,mul_assoc]
  rw [←hZ,←List.append_assoc,Tower.cls_append] at ass
  rw [eqz]
  exact mul_right_cancel ass

end Burnside253.Paths.WindowTurn
end

-- Burnside253/ResidueCases
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open First BurnsideOdd.S71d Burnside253.Stage
open Decided (fixedWords)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)}

/-- A run of seven periods suffices with opposed directions. Otherwise
we either retain all eight periods or record the excess on the old
left cut so that a mark in the periodic word forces a single line. -/
def CapRoom (T : TowerFull m n 10 0 (k : ℕ∞))
    (T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞))
    (F H R a S B : Wd m) (α : ℕ) : Prop :=
  8*a.length ≤ B.length ∨ OpposedStrong T a ∨
    (92*a.length+α*a.length < H.length ∧ 100*a.length+α*a.length < H.length+B.length ∧
      LeftExcess T' F R a S H B α)

/-- The translation by α complete periods may depend on the exponent.
The preceding rank is invoked with the translated bounds. -/
def Remainder (T : TowerFull m n 10 0 (k : ℕ∞))
    (T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)) : Prop :=
  (∀ {F H R a S U b B : Wd m} {α : ℕ},
    Ready T' (withRoots T') F H R a S →
    H++B++U <+: (List.replicate n a).flatten →
    110*a.length+α*a.length < H.length+B.length+U.length →
    Selection.Root T' (k+1) b → a.length < b.length →
    ExactArm T' (F++H++R) (F++(H++B)) U b →
    89*a.length+α*a.length ≤ H.length → H.length ≤ 93*a.length+α*a.length →
    0<U.length → 7*a.length < B.length → CapRoom T T' F H R a S B α → False) ∧
  (∀ {F H R a S U b B E : Wd m},
    Ready T' (withRoots T') F H R a S →
    H++B++U++E <+: (List.replicate n a).flatten →
    109*a.length < H.length+B.length+U.length →
    119*a.length < H.length+B.length+U.length+E.length →
    Selection.Root T' (k+1) b → a.length < b.length →
    ClosedArm T' (F++H++R) (F++(H++B)) U b E →
    6*a.length < U.length → B.length < 10*a.length → 9*a.length ≤ E.length →
    (H.length ≤ 93*a.length ∨ 10*a.length < U.length ∨ LeftExcess T' F R a S H B 0) → False)

set_option maxHeartbeats 1800000 in
theorem NearPay.step [Stable T] [Splice6 T] [ForkActive T] (mix : Mix T')
    (sel : Selection.UpTo T k) (pos : 0<k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    (res : Remainder T T') : NearPay T' := by
  have lb := Stable.lb (T:=T)
  have odd := Stable.ho (T:=T)
  intro F H R a S U b B E r full first last hb lt arm wide cap ss zone
  rcases zone with ⟨α,large,price⟩|⟨room,alt⟩
  swap
  · exact res.2 r full first last hb lt arm wide ss room alt
  have recov := arm.exactArm
  have sub := (List.prefix_append (H++B++U) E).trans full
  have fr : FracPower b U := by
    obtain ⟨_,_,_,_,_,f,_,_⟩ := recov.simple
    exact Sec72.fracPower_infix f List.infix_append_right
  have fa : FracPower a U := ⟨n,List.infix_append_right.trans sub.isInfix⟩
  have over := (double_read_zero r.pos r.root hb lt.ne fa fr).2.2
  have force (big : 10*a.length < U.length) (sh : 17*a.length < B.length+U.length) :
      OpposedStrong T a := by
    have bsmall := (near_size r.pos r.root hb lt fa fr big).1
    exact recov.simple.force_opposed_strong (T:=T) (Stable.mix (T:=T)) (by omega) (by omega)
      sel pos can rels r sub (by rw [List.length_append];omega) hb lt fr (by omega)
      bsmall (by omega) (by rw [List.length_append];omega)
  by_cases early : H.length ≤ 92*a.length+α*a.length
  · apply res.1 (α:=α) r sub large hb lt recov (by omega) (by omega) (by omega) (by omega)
    rcases le_or_gt (8*a.length) B.length with enough|short
    · exact .inl enough
    exact .inr (.inl (force (by omega) (by omega)))
  have late := Nat.lt_of_not_ge early
  have left := price.resolve_left early
  have remember := left
  obtain ⟨X,Y,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,cut,hp,hq,hm,bad⟩ := left
  rw [Nat.mul_assoc] at bad
  have ox := (r.margins8 mix (by omega) rfl cut hp hq hm).1
  have big : 10*a.length < U.length := by
    by_contra! fail
    exact res.1 (α:=α) r sub (by omega) hb lt recov (by omega) (by omega) (by omega) (by omega)
      (.inr (.inr ⟨late,by omega,remember⟩))
  have bsmall := (near_size r.pos r.root hb lt fa fr big).1
  have opposite := recov.simple.five_opposed (T:=T) inferInstance (by omega) (by omega)
    sel pos can rels r sub (by rw [List.length_append];omega) hb lt fr (by omega)
      bsmall (by omega) (by rw [List.length_append];omega)
  have one : OneCap T' a := by
    intro I L R₀ P Q root x y
    exact opposite.single (by omega) sel can rels r.root root x y
  have leftCap := one.margins mix (by omega) r cut hp hq hm
  have bound : H.length ≤ 93*a.length+α*a.length := by omega
  have opp := force big (by omega)
  have near : B.length ≤ 7*a.length := by
    by_contra! room
    exact res.1 (α:=α) r sub (by omega) hb lt recov (by omega) (by omega) (by omega) room
      (.inr (.inl opp))
  have sb : b.length < 10*a.length := by
    by_contra! far
    obtain ⟨j,pre⟩ := S44.rot_pow_prefix (k:=10) r.root.prim.length_pos fa big.le
    have part := Sec72.fracPower_infix fr pre.isInfix
    obtain ⟨v,seen⟩ := S41.fracPower_cycle part (by rw [length_flatten_replicate,List.length_rotate];omega)
    exact (r.root.rotate r.pos le_rfl j).excludes hb ⟨v,seen.isInfix⟩
  have mul : (99+α)*a.length=99*a.length+α*a.length := Nat.add_mul ..
  let t := H.length+B.length-(99+α)*a.length
  have before : (H++B).length = (99+α)*a.length+t := by
    unfold t
    rw [List.length_append]
    omega
  have here : U.length+t > 11*a.length := by unfold t;omega
  have excess : d₂.length+2*t ≤ P.length := by unfold t;omega
  refine (short_tail_margin one mix (by omega) ?_ r cut hp hq hm).not_ge excess
  intro I pref long L A E Z x y
  have tail := overlap_tail sub fr before here sb over pref long
  refine tail_prohibits (by omega) sel can rels r.root tail ?_ x y
  obtain ⟨c,S,T'',hc,gx,gy,fx,fy,xl,yl,_⟩ := opp
  exact ⟨c,S,T'',hc,gx,gy,fx,fy,xl,yl⟩

#print axioms NearPay.step
end Burnside253.Paths.WindowTurn
end
