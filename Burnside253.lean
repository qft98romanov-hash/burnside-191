module
public import DenseEnds
public import EndRank
public import Stage31
public import Stage48
public import Stage49

@[expose] public section

-- Burnside253/HushEnd
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}

theorem hush_end [Stable T] [Splice6 T] (lb : 191 ≤ n) : NoHush T one := by
  intro L E R U M V D X Z P F G a Q prep left right pre suf ml mr structured win ha word late early room calm
  exact hush_impossible prep lb left right pre suf ml mr structured win ha word late early room calm

#print axioms hush_end
end Burnside253.Paths.WindowTurn
end

-- Burnside253/NarrowFinish
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Paths Paths.Hub Paths.Track Paths.WindowTurn

def NarrowStep (n : ℕ) (lb : 191 ≤ n) : Prop :=
  ∀ (j : ℕ) (T : TowerFull 2 n 10 0 ((j+1 : ℕ) : ℕ∞)),
    Selection.UpTo T (j+1) → Mix T → Splice6 T → NearPay T → NoHush T (by omega)

theorem reduced_of_narrow {n : ℕ} (lb : 191 ≤ n) (odd : n%2=1)
    (last : NarrowStep n lb) : ReducedStep n := by
  intro j T T' sel mix six near can rels
  have pos := Nat.succ_pos j
  letI : Stable T := ⟨mix,lb,odd,sel,pos⟩
  letI : Splice6 T := six
  have product : PreviousProduct T lb := previous_product lb odd sel pos mix six near
  have quiet : QuietClear T lb := quiet_clear lb odd sel pos mix six near
  letI : ForkActive T := ⟨near⟩
  constructor
  · intro F H R a S U b B α r sub large hb lt recov late early wide room alt
    exact narrow_rank (α:=α) mix lb odd sel pos can rels quiet product (last j T sel mix six near)
      r sub large hb lt recov late early wide room alt
  intro F H R a S U b B E r sub first total hb lt recov wide short room alt
  exact terminal_rank mix lb odd sel pos can rels quiet product
    r sub first total hb lt recov wide short room alt

/-- The same induction step works for every odd exponent at least 191. -/
theorem reduced_for_odd (n : ℕ) (lb : 191 ≤ n) (odd : n%2=1) : ReducedStep n := by
  apply reduced_of_narrow lb odd
  intro j T sel mix six _
  letI : Stable T := ⟨mix,lb,odd,sel,Nat.succ_pos j⟩
  letI : Splice6 T := six
  intro L E R U M V D X Z P F G a Q prep left right pre suf ml mr structured win ha word late early room calm
  exact hush_impossible prep lb left right pre suf ml mr structured win ha word late early room calm

/-- Infinitude in rank two, with the exponent kept as a variable throughout. -/
theorem infinite_odd_two (n : ℕ) (lb : 191 ≤ n) (odd : n%2=1) :
    Infinite (Burnside 2 n) :=
  via_residue lb odd (reduced_for_odd n lb odd)
    (fun j _ hs => product_fast lb odd hs (Nat.succ_pos j))

#print axioms reduced_for_odd
#print axioms infinite_odd_two
end Burnside253
end

-- Burnside253/NarrowBinary
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253
universe u
/-- Power relations on an arbitrary basis. -/
abbrev powersOn (ι : Type u) (n : ℕ) : Subgroup (FreeGroup ι) :=
  Subgroup.normalClosure {g : FreeGroup ι | ∃ x, g = x ^ n}

/-- Both a quotient of the basis and passage to a divisor of the
exponent induce a surjection. -/
theorem infinite_of_basis_map {ι : Type u} {κ : Type*} {d n : ℕ}
    {f : ι → κ} (onto : Function.Surjective f) (div : d ∣ n)
    (base : Infinite (FreeGroup κ ⧸ powersOn κ d)) :
    Infinite (FreeGroup ι ⧸ powersOn ι n) := by
  let φ := FreeGroup.map f
  have h : powersOn ι n ≤ (powersOn κ d).comap φ := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨x,rfl⟩
    apply Subgroup.mem_comap.mpr
    apply Subgroup.subset_normalClosure
    obtain ⟨j,rfl⟩ := div
    exact ⟨φ x ^ j,by rw [map_pow,mul_comm d j,pow_mul]⟩
  exact Infinite.of_surjective _ (QuotientGroup.map_surjective_of_surjective _ _ φ
    (QuotientGroup.mk_surjective.comp (FreeGroup.map_surjective onto)) h)

end Burnside253

namespace Burnside253.Paths.Hub
open Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action Track First BurnsideOdd.S71d Burnside253.Stage
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Decided (fixedWords)

theorem selectedTowerOdd {n : ℕ} (lb : 191 ≤ n) (ho : n%2=1) (res : ReducedStep n) :
    ∃ T : TowerFull 2 n 10 0 ⊤, ∀ r, r ≠ 2 → T.toTower.RelSpecAt r := by
  obtain ⟨U,h,hu⟩ := residue_seed (by omega) ho
  have par : Step.Parameters n ((n+83)/2) ((n-83)/2) := by constructor <;> omega
  let inv : Invariant n := fun _ T => Mix T ∧ Splice6 T ∧ NearPay T
  let first : Good inv 0 := ⟨U,h,hu⟩
  suffices next : Next par inv from
    ⟨limitTower par inv first next, limit_spec par inv first next⟩
  intro j u
  have hs := u.2.1
  obtain ⟨hmix,six,fork⟩ := u.2.2
  letI : Stable u.1 := ⟨hmix,lb,ho,hs,by omega⟩
  letI : Splice6 u.1 := six
  have local_ok := (products_local_iff lb ho hs (by omega) (.inl hmix)).mp
    ((products_iff_ih10 lb ho hs (by omega)).mpr (product_fast lb ho hs (Nat.succ_pos j) hmix six fork))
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
  exact NearPay.step (hmix.promote lb ho hs (by omega) can rels) hs (by omega) can rels
    (res j u.1 (Step.finish par u.1 hs D inp) hs hmix six fork can rels) r full first last hb lt arm wide cap ss zone


end Burnside253.Paths.Hub
namespace Burnside253.Binary
open BurnsideOdd
universe u

/-- Distinct reduced words avoiding 43rd powers have distinct images. -/
theorem separation43 (n : ℕ) (hn : 191 ≤ n) (ho : n%2 = 1) (res : Paths.Hub.ReducedStep n) :
    Set.InjOn (image n) {w : Wd 2 | FreeGroup.IsReduced w ∧ Avoids43 w} := by
  obtain ⟨T,spec⟩ := Paths.Hub.selectedTowerOdd hn ho res
  intro u hu v hv eq
  exact separate T hn spec hu.1 hv.1 hu.2 hv.2 eq

/-- Simultaneously separate binary messages of every finite length. -/
theorem encode_injective (n : ℕ) (hn : 191 ≤ n) (ho : n%2 = 1) (res : Paths.Hub.ReducedStep n) :
    Function.Injective (fun s : List Bool => image n (word s)) := by
  intro x y eq
  obtain ⟨rx,fx,ax,_⟩ := properties x
  obtain ⟨ry,fy,ay,_⟩ := properties y
  have h := separation43 n hn ho res (x₁ := word x) (x₂ := word y) ⟨rx,fx⟩ ⟨ry,fy⟩ eq
  exact ax.symm.trans ((congrArg (signs 1) h).trans ay)

/-- There are at least 2^r elements in the radius-2r ball. No claim that
    these particular signed representatives are geodesic is needed. -/
theorem binary_ball (n : ℕ) (hn : 191 ≤ n) (ho : n%2 = 1) (res : Paths.Hub.ReducedStep n) (r : ℕ) :
    ∃ f : (Fin r → Bool) → Wd 2, (∀ x, (f x).length = 2*r ∧ FreeGroup.IsReduced (f x)) ∧
      Function.Injective (fun x => image n (f x)) := by
  refine ⟨fun x => word (List.ofFn x), fun x => ?_, ?_⟩
  · obtain ⟨a,_,_,b⟩ := properties (List.ofFn x)
    exact ⟨b.trans (by rw [List.length_ofFn]),a⟩
  · intro x y h
    exact List.ofFn_injective (encode_injective n hn ho res h)

/-- Infinitude from the binary encoding, independent of the old final theorems. -/
theorem infinite_binary (n : ℕ) (hn : 191 ≤ n) (ho : n%2 = 1) (res : Paths.Hub.ReducedStep n) :
    Infinite (Burnside 2 n) := by
  apply Infinite.of_injective (fun i : ℕ => image n (word (List.replicate i false)))
  intro i j h
  have eq := encode_injective n hn ho res (a₁:=List.replicate i false) (a₂:=List.replicate j false) h
  simpa using congrArg List.length eq

end Burnside253.Binary

#print axioms Burnside253.Binary.binary_ball
#print axioms Burnside253.Binary.infinite_binary
end

-- Burnside253/Advance/Normal
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Paths.Hub
open Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action Track First BurnsideOdd.S71d Burnside253.Stage
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Decided (fixedWords)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}

private theorem seed_nf (lb : 191 ≤ n) (ho : n%2=1) :
    ∃ U : TowerFull 2 n 10 0 ((1 : ℕ) : ℕ∞), Selection.UpTo U 1 ∧ (∀ A, A ∈ U.Can 1 ↔ NF n A) ∧ Direct.Last U (n-44) 1 ∧ Mix U ∧ Splice6 U ∧ NearPay U := by
  have hn : 3 ≤ n := by omega
  obtain ⟨U,hs,_,_,fix,nf⟩ := First.initial (m := 2) hn ho (by decide : 5 ≤ 10) _
    (towerZeroTriv_decTriv n 10 (by decide))
  refine ⟨U,⟨fun _ => hs 1 le_rfl, fun j hj h => False.elim (by omega)⟩,nf,Direct.seed hs nf (by omega),?_⟩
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
  refine ⟨mix,?_,NearPay.seed lb ho hs mix fix nf⟩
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

theorem tower_nf (lb : 191 ≤ n) (ho : n%2=1)
    (res : ReducedStep n)
    (prod : ∀ (j : ℕ) (T : TowerFull 2 n 10 0 ((j+1 : ℕ) : ℕ∞)),
      Selection.UpTo T (j+1) → Mix T → Splice6 T → NearPay T → IH10At lb T) :
    ∃ T : TowerFull 2 n 10 0 ⊤, (∀ r, r ≠ 2 → T.toTower.RelSpecAt r) ∧
      Direct.Retains T (n-44) ∧ (∀ A, A ∈ T.Can 1 ↔ NF n A) := by
  obtain ⟨U,h,nf,hu⟩ := seed_nf lb ho
  have par : Step.Parameters n ((n+83)/2) ((n-83)/2) := by constructor <;> omega
  let inv : Invariant n := fun j T => Direct.Last T (n-44) j ∧ Mix T ∧ Splice6 T ∧ NearPay T
  let first : Good inv 0 := ⟨U,h,hu⟩
  suffices H : Next par inv by
    refine ⟨limitTower par inv first H, limit_spec par inv first H,
     Direct.last_limit first H (fun _ _ z => z.1),?_⟩
    have a := (limit_extends par inv first H 1).can_set_eq (show 1 < (1:ℕ)+1 by decide)
    have b := (coherent par inv first H 1 0 (by decide)).can_set_eq (show 1 < (0:ℕ)+1+1 by decide)
    intro A
    rw [a,b]
    exact nf A
  intro j u
  have hs := u.2.1
  obtain ⟨_,hmix,six,fork⟩ := u.2.2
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
  refine ⟨D,inp,Direct.promote (U:=u.1) (D:=D) (Decided.basic227 lb ho hs (by omega)).small,hmix.promote lb ho hs (by omega) can rels,six.promote lb ho hs (by omega) can rels,?_⟩
  letI : ForkActive u.1 := ⟨fork⟩
  intro F H R a S U b B E r full first last hb lt arm wide cap ss zone
  exact NearPay.step (hmix.promote lb ho hs (by omega) can rels) hs (by omega) can rels
    (res j u.1 (Step.finish par u.1 hs D inp) hs hmix six fork can rels) r full first last hb lt arm wide cap ss zone

end Burnside253.Paths.Hub
end

-- Burnside253/Advance/Ball
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Direct
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.Ind LocalGeometry Paths.Hub
variable {n : ℕ} {T : TowerFull 2 n 10 0 ⊤} {A B : Wd 2}

theorem tower_ball (n : ℕ) (hn : 191 ≤ n) (ho : n%2=1) (res : ReducedStep n) :
    ∃ T : TowerFull 2 n 10 0 ⊤, (∀ r, r ≠ 2 → T.toTower.RelSpecAt r) ∧
      Retains T (n-44) ∧ ∀ A, A ∈ T.Can 1 ↔ First.NF n A :=
  tower_nf hn ho res (fun j _ hs => product_fast hn ho hs (Nat.succ_pos j))

theorem nonconstant (hn : 2 ≤ n) (spec : T.toTower.RelSpecAt 1)
    {i : ℕ} (hi : 1 < i) {a : Wd 2} (ha : a ∈ Rt T.toTower i) (pos : 0 < a.length) :
    2 ≤ a.length := by
  by_contra! small
  have len : a.length = 1 := by omega
  obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp len
  have h1 : (List.replicate n [c]).flatten ∈ T.Rel 1 := by
    rw [(spec.1 rfl)]
    refine ⟨[c],rfl,?_,rfl⟩
    change FreeGroup.IsReduced (_ ++ _)
    rw [List.flatten_replicate_singleton,← List.replicate_add]
    exact First.isReduced_rep _ _
  have lim := (T.ih5 1 i le_top [c] [c] _ le_rfl hi.le h1 ha
    (List.prefix_refl _) (List.prefix_refl _)).1 hi
  rw [length_flatten_replicate,List.length_singleton] at lim
  omega

theorem ball_canonical (hn : 191 ≤ n) (spec : T.toTower.RelSpecAt 1)
    (ret : Retains T (n-44)) (nf : ∀ A, A ∈ T.Can 1 ↔ First.NF n A)
    (hA : First.NF n A) (small : A.length ≤ n-44) (i : ℕ) : A ∈ T.Can i := by
  induction i with
  | zero =>
    rw [T.ih1_zero]
    exact ⟨A,by rw [T.can_zero,hA.1.reduce_eq]⟩
  | succ i ih =>
    by_cases z : i=0
    · subst i; exact (nf _).mpr hA
    apply ret i A ih
    intro a u ha fr sub
    by_cases hz : a.length = 0
    · obtain ⟨j,h⟩ := fr
      have le := h.length_le
      rw [length_flatten_replicate,hz,Nat.mul_zero] at le
      rw [hz];omega
    have le := nonconstant (i:=i+1) (by omega) spec (by omega) ha (by omega)
    have := Nat.mul_le_mul_left (n-44) le
    have := sub.length_le
    omega

theorem normal_ball (n : ℕ) (hn : 191 ≤ n) (ho : n%2=1) (res : ReducedStep n) :
    Set.InjOn (Binary.image n) {w : Wd 2 | First.NF n w ∧ w.length ≤ n-44} := by
  obtain ⟨T,spec,ret,nf⟩ := tower_ball n hn ho res
  rintro u ⟨hu,fu⟩ v ⟨hv,fv⟩ eq
  have h : (FreeGroup.mk u)⁻¹ * FreeGroup.mk v ∈ Subgroup.normalClosure (powers 2 n) :=
    QuotientGroup.eq.mp eq
  rw [← Direct.kernel_union (ordinary T (by omega)) (by decide) (by omega) spec] at h
  obtain ⟨r,hr⟩ := h
  have e := (T.ih8 r le_top u v).mp hr
  rwa [T.ih6 r le_top _ (ball_canonical hn (spec 1 (by decide)) ret nf hu fu r),
    T.ih6 r le_top _ (ball_canonical hn (spec 1 (by decide)) ret nf hv fv r)] at e

theorem reduced_ball (n : ℕ) (hn : 191 ≤ n) (ho : n%2=1) (res : ReducedStep n) :
    Set.InjOn (Binary.image n) {w : Wd 2 | FreeGroup.IsReduced w ∧ 2*w.length < n} := by
  apply (normal_ball n hn ho res).mono
  rintro w ⟨red,lt⟩
  refine ⟨⟨red,?_⟩,by omega⟩
  intro c j hj
  have := hj.length_le
  rw [List.length_replicate] at this
  omega

theorem separation73 (res : ReducedStep 191) :
    Set.InjOn (Binary.image 191) {w : Wd 2 | FreeGroup.IsReduced w ∧ Avoids 73 w} := by
  obtain ⟨T,spec,ret,_⟩ := tower_ball 191 le_rfl (by decide) res
  exact separate (by decide) ret spec (by decide)

#print axioms separation73
#print axioms normal_ball
#print axioms reduced_ball
end Burnside253.Direct
end

-- Burnside253/Final191
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253
open BurnsideOdd Paths Paths.Hub Paths.WindowTurn
universe u

/-- A nontrivial set of generators admits a surjection onto two generators.
This also gives infinitude at any exponent divisible by an odd d ≥ 191. -/
theorem infinite_of_odd_divisor (ι : Type u) [Nontrivial ι] (d n : ℕ)
    (lb : 191 ≤ d) (odd : d%2=1) (dv : d ∣ n) :
    Infinite (FreeGroup ι ⧸ powersOn ι n) := by
  classical
  obtain ⟨x,y,h⟩ := exists_pair_ne ι
  let f (i : ι) : Fin 2 := if i=x then 0 else 1
  have onto : Function.Surjective f := by
    intro j
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
    · exact ⟨x,by simp [f]⟩
    · exact ⟨y,by simp [f,h.symm]⟩
  exact infinite_of_basis_map onto dv (infinite_odd_two d lb odd)

/-- The rank can be any cardinality greater than one. -/
theorem infinite_odd_bases (ι : Type u) [Nontrivial ι] (n : ℕ)
    (lb : 191 ≤ n) (odd : Odd n) :
    Infinite (FreeGroup ι ⧸ powersOn ι n) := by
  obtain ⟨k,hk⟩ := odd
  exact infinite_of_odd_divisor ι n n lb (by omega) (dvd_refl n)

/-- The free Burnside group of rank m ≥ 2 and odd exponent n ≥ 191 is infinite. -/
theorem infinite_all_ranks (m n : ℕ) (hm : 2 ≤ m) (hn : 191 ≤ n) (ho : Odd n) :
    Infinite (Burnside m n) := by
  letI : Nontrivial (Fin m) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩⟩
  exact infinite_odd_bases (Fin m) n hn ho

/-- The main result, stated solely in terms of the free group and normal closure. -/
theorem infinite_odd (m n : ℕ) (hm : 2 ≤ m) (hn : 191 ≤ n) (ho : Odd n) :
    Infinite (FreeGroup (Fin m) ⧸ Subgroup.normalClosure
      {g : FreeGroup (Fin m) | ∃ x, g = x ^ n}) :=
  infinite_all_ranks m n hm hn ho

/-- A second proof of infinitude using the binary encoding. -/
theorem Binary.direct_odd (n : ℕ) (lb : 191 ≤ n) (ho : n%2=1) :
    Infinite (Burnside 2 n) :=
  Binary.infinite_binary n lb ho (reduced_for_odd n lb ho)

theorem Binary.ball_odd (n : ℕ) (lb : 191 ≤ n) (ho : n%2=1) (r : ℕ) :
    ∃ f : (Fin r → Bool) → Wd 2, (∀ x, (f x).length = 2*r ∧ FreeGroup.IsReduced (f x)) ∧
      Function.Injective (fun x => Binary.image n (f x)) :=
  Binary.binary_ball n lb ho (reduced_for_odd n lb ho) r

theorem reduced_191 : ReducedStep 191 := reduced_for_odd 191 le_rfl (by decide)

theorem infinite191 :
    Infinite (FreeGroup (Fin 2) ⧸ Subgroup.normalClosure
       {g : FreeGroup (Fin 2) | ∃ x, g = x ^ 191}) :=
  infinite_odd_two 191 le_rfl (by decide)

theorem Binary.direct191 : Infinite (Burnside 2 191) :=
  Binary.infinite_binary 191 le_rfl (by decide) reduced_191

theorem Binary.ball191 (r : ℕ) :
    ∃ f : (Fin r → Bool) → Wd 2, (∀ x, (f x).length = 2*r ∧ FreeGroup.IsReduced (f x)) ∧
      Function.Injective (fun x => Binary.image 191 (f x)) :=
  Binary.binary_ball 191 le_rfl (by decide) reduced_191 r

theorem Direct.power73 :
    Set.InjOn (Binary.image 191) {w : Wd 2 | FreeGroup.IsReduced w ∧ Direct.Avoids 73 w} :=
  Direct.separation73 reduced_191

theorem Direct.normal191 :
    Set.InjOn (Binary.image 191) {w : Wd 2 | First.NF 191 w ∧ w.length ≤ 147} :=
  Direct.normal_ball 191 le_rfl (by decide) reduced_191

theorem Direct.reduced191 :
    Set.InjOn (Binary.image 191) {w : Wd 2 | FreeGroup.IsReduced w ∧ w.length ≤ 95} := by
  apply (Direct.reduced_ball 191 le_rfl (by decide) reduced_191).mono
  rintro w ⟨red,le⟩
  exact ⟨red,by omega⟩

theorem infinite_multiples191 (ι : Type u) [Nontrivial ι] (n : ℕ)
    (dv : 191 ∣ n) : Infinite (FreeGroup ι ⧸ powersOn ι n) := by
  exact infinite_of_odd_divisor ι 191 n le_rfl (by decide) dv

theorem infinite_all_bases191 (ι : Type u) [Nontrivial ι] :
    Infinite (FreeGroup ι ⧸ Subgroup.normalClosure {g : FreeGroup ι | ∃ x, g = x ^ 191}) :=
  infinite_multiples191 ι 191 (dvd_refl _)

/-- The free Burnside group of every finite rank at least two is infinite. -/
theorem infinite_rank191 (m : ℕ) (hm : 2 ≤ m) :
    Infinite (BurnsideOdd.Burnside m 191) := by
  exact infinite_all_ranks m 191 hm le_rfl ⟨95,rfl⟩

theorem infinite_rank193 (m : ℕ) (hm : 2 ≤ m) :
    Infinite (Burnside m 193) :=
  infinite_all_ranks m 193 hm (by decide) ⟨96,rfl⟩

theorem infinite_rank195 (m : ℕ) (hm : 2 ≤ m) :
    Infinite (Burnside m 195) :=
  infinite_all_ranks m 195 hm (by decide) ⟨97,rfl⟩

theorem infinite_rank197 (m : ℕ) (hm : 2 ≤ m) :
    Infinite (Burnside m 197) :=
  infinite_all_ranks m 197 hm (by decide) ⟨98,rfl⟩

theorem infinite_rank199 (m : ℕ) (hm : 2 ≤ m) :
    Infinite (Burnside m 199) :=
  infinite_all_ranks m 199 hm (by decide) ⟨99,rfl⟩

#print axioms infinite_odd
#print axioms infinite_all_ranks
#print axioms infinite_odd_bases
#print axioms Binary.direct_odd
#print axioms Binary.ball_odd
#print axioms infinite_rank197
#print axioms infinite_rank199
#print axioms infinite_rank191
#print axioms infinite191
#print axioms Binary.direct191
#print axioms Direct.power73
#print axioms infinite_all_bases191
end Burnside253
end
