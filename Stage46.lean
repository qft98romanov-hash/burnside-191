module
public import Stage27
public import Stage28
public import Stage33
public import Stage40
public import Stage43
public import Stage44
public import Stage45

@[expose] public section

-- Burnside253/SoftProtectResidual
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Transfer of a full marker in the residual fraction to the
complementary turn in the fixed operand (the first case of (15)). -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {c d π j t : ℕ} {Y : Config m} {b S R' H : Wd m}

namespace Protect
local notation "cv" => T.toTower.cls k

theorem through (r : Ready T (withRoots T) L U R b S)
    (g : Corresponds T (withRoots T) L R S A B R')
    (old : X ∈ T.Can k) (pre : D++H <+: X)
    (cls : cv D = cv (L++M)) (power : M++H <+: invRev (List.replicate n b).flatten)
    (short : M.length+H.length+U.length+10*b.length ≤ n*b.length)
    (gate : Marker T k P) (at_end : P <:+ X.take t)
    (lo : D.length+P.length ≤ t) (hi : t ≤ D.length+H.length) :
    X.take t <+: A++B := by
  let z := t-D.length
  have le : z ≤ H.length := by unfold z;omega
  have sub : X.take t = D++H.take z := by
    obtain ⟨J,hj⟩ := pre
    rw [←hj,List.take_append_of_le_length (by rw [List.length_append];omega),
      show t=D.length+z by unfold z;omega,List.take_length_add_append]
  have pow : (invRev (List.replicate n b).flatten).take (M.length+z) = M++H.take z := by
    obtain ⟨J,hj⟩ := power
    rw [←hj,List.take_append_of_le_length (by rw [List.length_append];omega),
      List.take_length_add_append]
  have back : P <:+ (invRev (List.replicate n b).flatten).take (M.length+z) := by
    rw [pow]
    rw [sub] at at_end
    apply List.IsSuffix.trans _ (List.suffix_append _ _)
    exact List.suffix_of_suffix_length_le at_end (List.suffix_append _ _)
      (by rw [List.length_take];unfold z;omega)
  have can := r.extension_can (Z:=X.take t) ⟨X.drop t,by rw [List.take_append_drop];exact old⟩
    gate at_end back
  have image : cv (X.take t) = cv (L++(invRev (List.replicate n b).flatten).take (M.length+z)) := by
    rw [pow,sub,←List.append_assoc,T.toTower.cls_append k D _,cls,T.toTower.cls_append k (L++M)]
  have size : M.length+z + U.length + 10*b.length ≤ n*b.length := by omega
  exact (r.extension rfl g size image can
    (m₀:=M.length+z) (by simp [Transport.part]) le_rfl).1


theorem residual (r : Ready T (withRoots T) L U R b S)
    (g : Corresponds T (withRoots T) L R S A B R')
    (old : X ∈ T.Can k) (pre : D++H <+: X)
    (cls : cv D = cv (L++M)) (power : M++H <+: invRev (List.replicate n b).flatten)
    (short : M.length+H.length+U.length+10*b.length ≤ n*b.length)
    (sl : GridSlice X Y.w c π d) (mark : CyclicMark T one W a P Q i)
    (hw : Primitive W) (eq : Y.w = F++ten W++G) (hi : d ≤ F.length+10*W.length)
    (lo : c ≤ (mark.sheet F.length).lo j) (fin : (mark.sheet F.length).hi (j+2) ≤ d)
    (good : j+2 < (mark.sheet F.length).size)
    (start : D.length ≤ π+((mark.sheet F.length).lo (j+2)-c))
    (stop : π+((mark.sheet F.length).hi (j+2)-c) ≤ D.length+H.length) :
    X.take (π+((mark.sheet F.length).hi j-c)) =
       A.take (π+((mark.sheet F.length).hi j-c)) ∧
       π+((mark.sheet F.length).hi j-c) ≤ A.length := by
  have adj := next_cell (mark.sheet F.length) j
  have adj' := next_cell (mark.sheet F.length) (j+1)
  have at2 : c ≤ (mark.sheet F.length).lo (j+2) :=
    (((lo.trans (Nat.le_add_right _ _)).trans adj).trans (Nat.le_add_right _ _)).trans adj'
  have late := end_gate sl mark eq good at2 fin
  obtain ⟨I,mi,suf⟩ := end_marker mark
  apply initial_bound (j:=j) r g sl mark hw eq hi lo fin
  apply through r g old pre cls power short mi (suf.trans late) _ stop
  have width := (mark.cells eq).width
  have := suf.length_le
  unfold Grid.hi
  omega


/-- Data for (15), with a based source and the actual corresponding
occurrence of the complementary turn, including the old upper bound. -/
def ReturnAt (T : TowerFull m n 10 0 (k : ℕ∞)) (L b X Z : Wd m) (e : ℕ) : Prop :=
  ∃ U R S A B C, X=L++U++R ∧ 21*b.length ≤ U.length ∧ 2*U.length ≤ (n+44)*b.length ∧
    Ready T (withRoots T) L U R b S ∧ Corresponds T (withRoots T) L R S A B C ∧
    Z.take e = A.take e ∧ e ≤ A.length

theorem type2_cls {d₁ d₂ d₃ : Wd m}
    (tri : (setData T (withRoots T)).toTower.Tri k d₁ d₂ d₃)
    (lp : L=U++d₁) : cv (U++d₃) = cv (L++d₂) := by
  have e := (setData T (withRoots T)).toTower.triAt_cls (i:=k) tri
  apply (T.toTower.cls_eq_iff le_rfl).mpr
  rw [←setData_can_of_le T (withRoots T) le_rfl]
  apply ((setData T (withRoots T)).toTower.cls_eq_iff le_rfl).mp
  rw [lp]
  simp only [(setData T (withRoots T)).toTower.cls_append,←e,mul_assoc]

end Protect
end Burnside253.Paths.Track
end

-- Burnside253/SoftProtectThird
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! The returning image cannot run past the last free cancellation of
a type-three product. The letter immediately preceding K' would have
to cancel with the next letter of the reduced product. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {b S C' H d₁ d₂ d₃ v₀ Y K J : Wd m} {e : ℕ}

namespace Protect

theorem first_start (h : Ready T (withRoots T) L U R b S)
    (g : Corresponds T (withRoots T) L R S A B C')
    (lead : D++K++J <+: A++B) (long : 11*b.length ≤ J.length)
    (fp : FracPower (invRev b) (invRev E++(K++J)))
    (red : FreeGroup.reduce ((D++E)++V) = (D++E)++V) (ne : E ≠ []) :
    D.length ≤ A.length := by
  by_contra! bad
  obtain ⟨z,cz,pz,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) h.pos rfl)
    g.1 ((at_root (D:=withRoots T) rfl h.pos).mpr (h.root.inverse le_rfl)) (h.cost rfl g).2.2.2
  obtain ⟨N,eq⟩ := lead
  rw [←eq,List.append_assoc D, List.append_assoc (D++_)] at run
  have rr := run.toReads
  rw [FreeGroup.invRev_length] at pz
  have len := congrArg List.length eq
  simp only [List.length_append] at len
  have hb := short_reversed (h.root.inverse le_rfl) fp red ne cz rr bad (by omega)
  rw [List.length_append] at hb
  omega

theorem take_base (src : P <+: X) (out : P <+: A++B) (lo : e ≤ P.length) (hi : e ≤ A.length) :
    X.take e = A.take e := by
  obtain ⟨J,j⟩ := src
  obtain ⟨S,s⟩ := out
  rw [←List.take_append_of_le_length (l₂:=B) hi,←s,←j,List.take_append_of_le_length lo,
    List.take_append_of_le_length lo]

end Protect
end Burnside253.Paths.Track
end

-- Burnside253/SoftProtectDetail
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! Keep the actual first product even for large complementary turns.
In the absorption case remember both ends of the free cancellation. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
namespace Protect

def Type2Info (T : TowerFull m n 10 0 (k : ℕ∞)) (P u Q a L M R : Wd m) : Prop :=
  ∃ v d₁ d₂ d₃ H e₁ e₂ e₃ v₀ Y, M=d₃++H++e₃ ∧ u++invRev v=(List.replicate n a).flatten ∧
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 P Q v L d₁ d₂ d₃ H e₁ e₂ e₃ R ∧
    (setData T (withRoots T)).TurnP1 k a P L d₁ d₂ d₃ v₀ Y

def Type3Info (T : TowerFull m n 10 0 (k : ℕ∞)) (P u Q a L H Y : Wd m) : Prop :=
  ∃ d₁ d₂ d₃ e₁ e₂ v₀ Y₀ K,
    (setData T (withRoots T)).TurnP1 k a P L d₁ d₂ d₃ v₀ Y₀ ∧
    d₃=H++e₁++K ∧ u=invRev v₀++invRev K++e₂++Y ∧
    FreeGroup.reduce ((L++H++e₁)++(e₂++(Y++Q)))=(L++H++e₁)++(e₂++(Y++Q))

def Detail (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (P u Q a L M R : Wd m) : Prop :=
  (L=P ∧ R=Q ∧ FracPower a M) ∨
  Type2Info T P u Q a L M R ∨
  ∃ H E Y, M=H++E++Y ∧ Y <:+ u ∧
    Sec72.Free (nextRoots T one).set 10 H ∧
    Sec72.Free (nextRoots T one).set 10 E ∧
    Sec72.Free (nextRoots T one).set 10 Y ∧
    (H≠[] → Y≠[] → R=Q ∧ Type3Info T P u Q a L H Y)

def ExactSpans (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (P u Q a X : Wd m) : Prop :=
  ∃ L M R, X=L++M++R ∧ L <+: P ∧ R <:+ Q ∧ Seam (nextRoots T one) L M R ∧
    SoftParts T P u Q a L M R ∧ Detail T one P u Q a L M R

def DetailedShape (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X Z U M V : Wd m) : Prop :=
  Sec72.Free (nextRoots T one).set 10 M ∨
  (∃ P x E y Q a i, P++x <+: X ∧ y++Q <:+ Z ∧ (Fits (roots (withRoots T) n) 62 E ∧
      ((x++E).length + 65*a.length ≤ n*a.length ∧
      (E++y).length + 65*a.length ≤ n*a.length)) ∧
    Selection.Root T k a ∧ (x++E++y) <+: (List.replicate i a).flatten ∧
    P++(x++E++y)++Q ∈ T.Can k ∧
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q ∧
    SoftParts T P (x++E++y) Q a U M V ∧ Detail T one P (x++E++y) Q a U M V)

theorem exact_cut {T₀ : TowerFull m n 10 0 (k : ℕ∞)}
    {L u R v : Wd m} {N : ℕ}
    (hn : 150 ≤ n) (rt : Selection.Root T₀ k a) (can : L++u++R ∈ T₀.Can k)
    (occ : ((setData T₀ (withRoots T₀)).toTower.ctxS (k+1) 10).MaxOcc L u R)
    (hu : u <+: (List.replicate N a).flatten)
    (hτu : 10*a.length ≤ u.length) (hv : TurnCompl n a u v) :
    (∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R',
      ((setData T₀ (withRoots T₀)).toTower.ctxS (k+1) 10).Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' ∧
      u++invRev v=(List.replicate n a).flatten ∧
      ∃ v₀ Y, (setData T₀ (withRoots T₀)).TurnP1 k a L L' D₁ D₂ D₃ v₀ Y) ∨
    (∃ L' H E₃ Z, T₀.can k (L++v++R) = L'++(H++E₃)++Z ∧ TurnTail n 10 a u R Z ∧
      n*a.length < u.length+20*a.length ∧ SoftLoss T₀ L u R a L' H E₃ Z ∧
      (∀ Y, H ≠ [] → Y ≠ [] → Z=Y++R → Type3Info T₀ L u R a L' H Y)) := by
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
      refine ⟨A₁, D₁, D₂, D₃, v', E₁, E₂, E₃, B',
        ⟨P.hL, hRE, hvD, by rw [hA'e] at hres;exact hres, hv'ne, P.tri, triE⟩,?_,v₀,Y,P⟩
      rcases hv with hv|hv
      · exact hv
      have := congrArg List.length hv
      rw [List.length_append,length_flatten_replicate] at this
      omega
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
      have price : n*a.length < u.length+20*a.length := by
        have htfrac : FracPower (invRev a) (invRev t) := by
          have sub := fracPower_invRev (show FracPower a t from ⟨n,
            List.infix_append_right.trans (show u++t <+: (List.replicate n a).flatten by
             rw [ht];exact P.inv_v₀).isInfix⟩)
          exact sub
        have hf := soft_side (one:=pos) (T:=T₀) (A:=E₁) ⟨_,_,_,triE,.inl rfl⟩
        have lt := Sec72.Free.bnd (nextRoots T₀ pos).rotate
          (show invRev a ∈ (nextRoots T₀ pos).set from rt.inverse le_rfl) hf _ (show invRev t <:+ E₁ from ⟨e,he⟩).isInfix htfrac
        rw [FreeGroup.invRev_length,FreeGroup.invRev_length] at lt
        omega
      refine ⟨L',H,E₃,B',by rw [←same,hres,eqL,List.append_assoc L' H E₃],tail,price,
        ⟨D₁,D₂,D₃,E₁,E₂,K,t',P.tri,triE,lp,ld,opt,.inl ⟨?_,hRE⟩⟩,?_⟩
      · exact ⟨_,by rw [kk];exact he⟩
      intro J _ ne e
      have len := congrArg List.length hRE
      rw [e,List.length_append,List.length_append] at len
      exact False.elim (ne (List.eq_nil_of_length_eq_zero (by omega)))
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
    have price : n*a.length < u.length+20*a.length := by
      omega
    refine ⟨L',H,E₃,B',by rw [←same,hres,eqL,List.append_assoc L' H E₃],tail,price,
      ⟨D₁,D₂,D₃,E₁,E₂,K,t',P.tri,triE,lp,ld,opt,.inr ⟨s,x,⟨_,hs⟩,by omega,kk,hQE,?_,v₀,Y,N,A₁,P,hs.symm,hu,can,by omega⟩⟩,?_⟩
    · rwa [←eqL,←hPE]
    intro J nh _ e
    have en := opt.resolve_left nh
    rw [en,List.nil_append] at kk
    have le : L'=A₁ := by
      rw [en,List.append_nil] at lp
      exact (List.append_cancel_right (lp.symm.trans P.hL))
    subst L'
    rw [e,←List.append_assoc _ J] at hQE
    have sc := List.append_cancel_right hQE
    refine ⟨_,_,_,E₁,E₂,_,_,x,P,by rw [ld,kk,List.append_assoc],?_,?_⟩
    · rw [←hs,sc];simp only [List.append_assoc]
    rw [hPE,hQE,eqL,e] at red
    rw [List.append_assoc _ J R] at red
    refine Eq.trans ?_ red
    apply FreeGroup.reduce.sound
    simp only [←FreeGroup.mul_mk,←FreeGroup.inv_mk]
    group

end Protect
end Burnside253.Paths.Track
end

-- Burnside253/SoftMatched
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! The same selected active site works for both types of receiving end.
Use the mark immediately before the split to separate its single image
from the returning prefix. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain entry live State)
open Windows.Terminal (endOK back delta)
open Square (Bar Span)
variable {m n k i j N s t u v q c d π l r b e L c' π' f : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {O Y O' Y' : Config m} {p p' : ℕ → ℕ} {A B : Chain} {x : State}
    {g : Cube T (withRoots T) one N p O}
    {P Q a W F G X Z U M V R D : Wd m} {H H' : Grid}
    {mark : CyclicMark T one W a P Q i}
variable {b' : ℕ}

open Cube (patch)

/-- The returned correspondence in the two actual decision charts. -/
def MatchedTurn (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (D X : Wd m) (u π : ℕ) : Prop :=
  ∃ (N N' : ℕ) (p p' : ℕ → ℕ) (O O' : Config m) (A B : Chain)
    (g : Cube T (withRoots T) one N p O) (f : Cube T (withRoots T) one N' p' O'),
    O.w=D ∧ O'.w=X ∧ Index (nextRoots T one) N p O ∧ Index (nextRoots T one) N' p' O' ∧
    Records g A ∧ Records f B ∧
    (∀ j, live A j → (entry A j).tie = g.priority listCode j) ∧
    (∀ j, live B j → (entry B j).tie = f.priority listCode j) ∧
    Incoming.ZeroTest B n ∧
    ∃ z ∈ active N (Incoming.solve A n), (O.s z).stop ≤ π ∧ ReturnPair g f z u ∧
      (∀ l s, g.w (patch z l s false) z = f.w (patch z l s false) z) ∧
      g.priority listCode z = f.priority listCode z

theorem Receiving.previous (h : Receiving T one X D H q c π d b)
    (hit : c ≤ H.lo (H.ends d)) (idx : H.ends d < H.size)
    (fc : f ≤ c) (touch : q < c → b=max q f) :
    0 < H.ends d ∧ f ≤ H.lo (H.ends d-1) := by
  have low : H.starts c ≤ H.ends d := le_of_not_gt (fun bad =>
    (H.starts_spec.mp bad).2.not_ge hit)
  suffices alt : 0 < H.ends d ∧ H.starts f < H.ends d by
    refine ⟨alt.1,le_of_not_gt (fun bad => ?_)⟩
    have := H.starts_spec.mpr ⟨show H.ends d-1 < H.size by omega,bad⟩
    omega
  have := H.starts_mono fc
  rcases h with ⟨⟨l,r,_,gap,eq⟩,empty⟩|⟨_,two,_⟩
  · have fb : f ≤ b := by rw [touch (l.trans r)];exact le_max_right ..
    have := H.starts_mono fb
    omega
  unfold Grid.whole at two
  omega

theorem GridSlice.initial_separator (sl : GridSlice D R c π L)
    (mark : CyclicMark T one W a P Q i) (eq : R=F++ten W++G)
    (idx : j < (mark.sheet F.length).size)
    (lo : c ≤ (mark.sheet F.length).lo j) (high : (mark.sheet F.length).hi j ≤ L) :
    ∃ B E K, Selection.Root T k B ∧ D=E++ten B++K ∧
      E.length=π+((mark.sheet F.length).lo j-c) ∧
      (E++ten B).length ≤ π+((mark.sheet F.length).hi j-c) := by
  obtain ⟨B,hB,_,x,_,_,e⟩ := mark.phase_root
  have pre : ten B <+: P := ⟨x,e.symm⟩
  have part := sl.initial_part (mark.cells eq) pre idx lo high
  let s := π+((mark.sheet F.length).lo j-c)
  have bound : s+(ten B).length ≤ π+((mark.sheet F.length).hi j-c) := by
    have := pre.length_le
    have := (mark.cells eq).width
    unfold s Grid.hi;omega
  have fit := sl.oldBound
  have hh : s ≤ D.length := by omega
  have w := (Transport.join D (Nat.le_add_right s (ten B).length)).symm
  change Transport.part D s (s+(ten B).length) = ten B at part
  rw [part] at w
  exact ⟨B,_,_,hB,w,by rw [List.length_take,min_eq_left hh],
    by rw [List.length_append,List.length_take,min_eq_left hh];exact bound⟩

end Burnside253.Paths.Track
end

-- Burnside253/SoftProtectTurn
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A shape with literal first-return data and all three 10-free pieces
when the second multiplication absorbs the remainder. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
namespace Protect
variable {d₁ d₂ d₃ e₁ e₂ e₃ H B' : Wd m}
theorem tail_exact {D : RankData m} {K Z : Wd m} (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (large : 10*a.length ≤ U.length) (hv : TurnCompl n a U V)
    (res : T.can k (P++V++Q) = K++Z) (tail : TurnTail n 10 a U Q Z) :
    (Z <:+ Q ∨ ∃ Y, Z = Y++Q ∧ Y <:+ U ∧ Sec72.Free (roots D n) 10 Y ∧ Fits (roots D n) 20 Y) ∨
    (∃ R, U = (List.replicate n a).flatten ++ R ∧ K++Z = P++R++Q) := by
  obtain ⟨s,hs,_,hz⟩ := tail
  rcases le_total Z.length Q.length with l|l
  · exact .inl (.inl (List.suffix_of_suffix_length_le hz (List.suffix_append _ _) l))
  obtain ⟨Y,rfl⟩ := List.suffix_of_suffix_length_le (List.suffix_append s Q) hz l
  have sy : Y <:+ U := by
    obtain ⟨J,ej⟩ := hz
    rw [← List.append_assoc] at ej
    exact (show Y <:+ s from ⟨J,List.append_cancel_right ej⟩).trans hs
  by_cases bad : Sec72.Free (roots D n) 10 Y
  · refine .inl (.inr ⟨Y,rfl,sy,bad,?_⟩)
    rw [← nextRoots_eq T D hn sel] at bad ⊢
    intro b hb M sub fr
    have := Sec72.Free.bnd (nextRoots T hn).rotate hb bad M sub fr
    omega
  rw [← List.append_assoc] at res ⊢
  obtain ⟨R,eq,he,_⟩ := literal hn sel rt can occ pre large hv res sy bad
  exact .inr ⟨R,eq,by rw [he]⟩


theorem exact_type2 (hn : 150 ≤ n)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (small : U.length ≤ n*a.length + 11*a.length)
    (hv : TurnCompl n a U V)
    (cut : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 P Q V L d₁ d₂ d₃ G e₁ e₂ e₃ R)
    (ordinary : U++invRev V=(List.replicate n a).flatten)
    {v₀ Y : Wd m} (p1 : (setData T (withRoots T)).TurnP1 k a P L d₁ d₂ d₃ v₀ Y) :
    ExactSpans T (by omega) P U Q a (T.can k (P++V++Q)) := by
  have pos : 1 ≤ n := by omega
  have sel : (withRoots T).Rel = Selection.nextRel T k := rfl
  have ld := grid_fit (one:=pos) (A:=d₃) ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
  have re := grid_fit (one:=pos) (A:=e₃) ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
  have res := cut.hres
  change (setData T (withRoots T)).can k _ = _ at res
  rw [setData_can_of_le T (withRoots T) le_rfl] at res
  refine ⟨L,d₃++G++e₃,R,by rw [res];simp only [List.append_assoc],
    ⟨_,cut.hL.symm⟩,⟨_,cut.hR.symm⟩,?_,.inr (.inl ⟨V,d₁,d₂,d₃,G,e₁,e₂,e₃,hv,cut,rfl,?_⟩),
    .inr (.inl ⟨_,_,_,_,_,_,_,_,_,_,rfl,ordinary,cut,p1⟩)⟩
  · have sub : G <:+: V := ⟨d₂,e₁,cut.hv.symm⟩
    rcases hv with eq|eq
    · rcases le_total (11*a.length) G.length with len|len
      · have e : V = invRev (invRev V) := FreeGroup.invRev_invRev.symm
        rw [e] at cut
        exact grid_residual hn sel rt can occ long eq cut len
      have pref : V <+: (List.replicate n (invRev a)).flatten :=
        ⟨invRev U,by rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,FreeGroup.invRev_invRev]⟩
      have mid : Fits (nextRoots T pos).set 22 G := by
        apply fragment_fit (by decide) (show invRev a ∈ (nextRoots T pos).set from rt.inverse le_rfl)
          (show FracPower (invRev a) G from ⟨n,sub.trans pref.isInfix⟩)
        rw [FreeGroup.invRev_length];omega
      exact .of_three ld mid re
    have mid := (remainder pos sel rt pre small eq).infix sub
    rw [← nextRoots_eq T (withRoots T) pos sel] at mid
    exact .of_three ld mid re
  have sub : G <:+: V := ⟨d₂,e₁,cut.hv.symm⟩
  rcases hv with eq|eq
  · have pref : V <+: (List.replicate n (invRev a)).flatten :=
      ⟨invRev U,by rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,FreeGroup.invRev_invRev]⟩
    have fr : FracPower (invRev a) V := ⟨n,pref.isInfix⟩
    refine .inl ⟨Sec72.fracPower_infix fr sub,?_⟩
    have l := grid_fit (one:=pos) (A:=d₂) ⟨_,_,_,cut.triD,.inr (.inl rfl)⟩
    have r := grid_fit (one:=pos) (A:=e₁) ⟨_,_,_,cut.triE,.inl rfl⟩
    rw [cut.hv] at fr
    have dl := l _ (rt.inverse le_rfl) _ (List.infix_refl _)
      (Sec72.fracPower_infix fr (List.infix_append_left.trans List.infix_append_left))
    have er := r _ (rt.inverse le_rfl) _ (List.infix_refl _)
      (Sec72.fracPower_infix fr List.infix_append_right)
    have len := congrArg List.length eq
    rw [List.length_append,FreeGroup.invRev_length,length_flatten_replicate,cut.hv,
      List.length_append,List.length_append] at len
    rw [FreeGroup.invRev_length] at dl er
    omega
  refine .inr ⟨⟨i,sub.trans ((show V <:+ U from ⟨_,eq.symm⟩).isInfix.trans pre.isInfix)⟩,?_⟩
  rw [eq,List.length_append,length_flatten_replicate]
  omega



theorem exact_tail {Y : Wd m} (pos : 1 ≤ n)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (large : 10*a.length ≤ U.length) (hv : TurnCompl n a U V)
    (small : U.length ≤ n*a.length + 11*a.length)
    (res : T.can k (P++V++Q) = L++(H++B)++Y) (tail : TurnTail n 10 a U Q Y)
    (cost : n*a.length < U.length + 20*a.length)
    (loss : SoftLoss T P U Q a L H B Y)
    (info : ∀ J, H≠[] → J≠[] → Y=J++Q → Type3Info T P U Q a L H J) :
    ExactSpans T pos P U Q a (T.can k (P++V++Q)) := by
  obtain ⟨left,fit⟩ : L <+: P ∧ Fits (nextRoots T pos).set 40 (H++B) := by
    obtain ⟨D₁,D₂,D₃,E₁,E₂,e,t,td,te,lp,cut,_⟩ := loss
    have f := grid_fit (one:=pos) (A:=D₃) ⟨_,_,_,td,.inr (.inr rfl)⟩
    have g := grid_fit (one:=pos) (A:=B) ⟨_,_,_,te,.inr (.inr rfl)⟩
    exact ⟨⟨e++D₁,by rw [lp,List.append_assoc]⟩,
      (f.infix (show H <+: D₃ from ⟨_,cut.symm⟩).isInfix).append g⟩
  have fs : Sec72.Free (nextRoots T pos).set 10 H ∧ Sec72.Free (nextRoots T pos).set 10 B := by
    obtain ⟨D₁,D₂,D₃,E₁,E₂,e,t,td,te,_,cut,_⟩ := loss
    refine ⟨?_,soft_side ⟨_,_,_,te,.inr (.inr rfl)⟩⟩
    intro c hc sub
    exact soft_side (A:=D₃) (one:=pos) ⟨_,_,_,td,.inr (.inr rfl)⟩ _ hc
      (sub.trans (show H <+: D₃ from ⟨_,cut.symm⟩).isInfix)
  rcases tail_exact pos rfl rt can occ pre large hv res tail with (s|⟨W,e,sw,free,f⟩)|⟨W,e,h⟩
  · obtain ⟨D,e⟩ := s
    exact ⟨L,H++B,Y,res,left,⟨D,e⟩,.of_fit (fit.mono (by decide)),
      .inr (.inr ⟨H,B,[],D,by simp,List.nil_suffix,e.symm,.inl rfl,cost,by simpa using loss⟩),
      .inr (.inr ⟨H,B,[],by simp,List.nil_suffix,fs.1,fs.2,soft_nil,by simp⟩)⟩
  · rw [← nextRoots_eq T (withRoots T) pos rfl] at f free
    exact ⟨L,H++B++W,Q,by rw [res,e];simp only [List.append_assoc],left,List.suffix_refl _,
      .of_fit ((fit.append f).mono (by decide)),
      .inr (.inr ⟨H,B,W,[],rfl,sw,by simp,.inr rfl,cost,by rw [←e];exact loss⟩),
      .inr (.inr ⟨H,B,W,rfl,sw,fs.1,fs.2,free,fun h1 h2 => ⟨rfl,info _ h1 h2 e⟩⟩)⟩
  · have f := remainder (D:=withRoots T) pos rfl rt pre small e
    rw [← nextRoots_eq T (withRoots T) pos rfl] at f
    have fw : FracPower a W := ⟨i,(show W <:+ U from ⟨_,e.symm⟩).isInfix.trans pre.isInfix⟩
    exact ⟨P,W,Q,res.trans h,List.prefix_refl _,List.suffix_refl _,.of_fit (f.mono (by decide)),
      .inl ⟨rfl,rfl,e,fw⟩,.inl ⟨rfl,rfl,fw⟩⟩

theorem detail_turn (hn : 150 ≤ n)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (upper : U.length ≤ n*a.length+75*a.length)
    (hv : TurnCompl n a U V) :
    ExactSpans T (by omega) P U Q a (T.can k (P++V++Q)) := by
  have pos : 1 ≤ n := by omega
  have sel : (withRoots T).Rel = Selection.nextRel T k := rfl
  have hp := rt.prim.length_pos
  rcases le_or_gt U.length (n*a.length + 11*a.length) with small|big
  · have large : 10*a.length ≤ U.length := by
      have := Nat.mul_le_mul_right a.length hn;omega
    rcases exact_cut hn rt can occ pre large hv with
      ⟨L,d₁,d₂,d₃,G,e₁,e₂,e₃,R,cut,ordinary,v₀,Y₀,p1⟩ | ⟨L,H,B,Y,res,tail,price,loss,info⟩
    · exact exact_type2 hn rt can occ pre long small hv cut ordinary p1
    exact exact_tail pos rt can occ pre large hv small res tail price loss info
  rcases hv with eq|eq
  · have := congrArg List.length eq
    rw [List.length_append,length_flatten_replicate] at this
    omega
  rw [eq] at can occ pre big upper
  simp only [List.length_append,length_flatten_replicate] at big upper
  have p : V <+: (List.replicate i a).flatten := by
    obtain ⟨Z,e⟩ := pre.trans (TowerFull.pow_prefix_le (Nat.le_add_left i n))
    rw [flatten_replicate_add,List.append_assoc] at e
    exact ⟨Z,List.append_cancel_left e⟩
  have tenV := S44b.prefix_pow_comparable (List.prefix_refl (List.replicate 10 a).flatten)
    p (by rw [length_flatten_replicate];omega)
  have old := (erase_old pos sel rt can tenV).1
  rw [T.ih6 k le_rfl _ old]
  obtain ⟨x,cx,per,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) pos sel)
    occ ((at_root sel pos).mpr rt) (show FracPower a _ from ⟨i,pre.isInfix⟩)
  have short := erase_run (d:=n) run (by rw [length_flatten_replicate,per])
  have seam : Seam (nextRoots T pos) P V Q :=
    .inr ⟨[],V,[],by simp,grid_empty,grid_empty,x,_,_,cx,short,by simp,by simp,by omega,by omega⟩
  exact ⟨P,V,Q,rfl,List.prefix_refl _,List.suffix_refl _,seam,
    .inl ⟨rfl,rfl,eq,⟨i,p.isInfix⟩⟩,.inl ⟨rfl,rfl,⟨i,p.isInfix⟩⟩⟩

end Protect
end Burnside253.Paths.Track
end

-- Burnside253/CheapSeam
section
-- SPDX-License-Identifier: GPL-3.0-only




namespace Burnside253.Paths.Track.Protect
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {X Z U M V : Wd m}

theorem DetailedShape.splitCenter (h : DetailedShape T one X Z U M V) :
    SplitCenter (nextRoots T one) M := by
  have free : ∀ A, Sec72.Free (nextRoots T one).set 10 A → Fits (nextRoots T one).set 20 A := by
    intro A f b hb W sub fr
    have := Sec72.Free.bnd (nextRoots T one).rotate hb f W sub fr
    omega
  have nil : Fits (nextRoots T one).set 20 [] := by
    intro b hb W sub fr
    have := sub.length_le
    simp only [List.length_nil] at this
    omega
  rcases h with f|⟨P,x,E,y,Q,a,i,_,_,_,rt,_,_,_,_,detail⟩
  · exact ⟨[],M,[],by simp,nil,nil,.inl (free _ f)⟩
  rcases detail with ⟨_,_,fr⟩|⟨v,d₁,d₂,d₃,G,e₁,e₂,e₃,v₀,Y,eq,comp,cut,_⟩|
      ⟨H,E,Y,eq,_,f₁,f₂,f₃,_⟩
  · exact ⟨[],M,[],by simp,nil,nil,.inr ⟨a,rt,fr⟩⟩
  · have ld := side_fit (T:=T) (D:=withRoots T) one rfl ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
    have re := side_fit (T:=T) (D:=withRoots T) one rfl ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
    rw [← nextRoots_eq T (withRoots T) one rfl] at ld re
    refine ⟨d₃,G,e₃,eq,ld,re,.inr ⟨invRev a,rt.inverse le_rfl,?_⟩⟩
    exact ⟨n,d₂,e₁++invRev (x++E++y),by
      rw [← S41.invRev_pow,← comp];conv_rhs => rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,cut.hv,List.append_assoc _ e₁]⟩
  · exact ⟨H,E,Y,eq,free _ f₁,free _ f₃,.inl (free _ f₂)⟩

end Burnside253.Paths.Track.Protect

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R A G B b : Wd m}

theorem OneGuard.clear (fa : Fits (nextRoots T one).set 20 A)
    (fb : Fits (nextRoots T one).set 20 B)
    (hb : b ∈ (nextRoots T one).set) (fr : FracPower b G)
    (len : G.length ≤ 11*b.length)
    (guard : OneGuard (nextRoots T one) (L++A) G b.length) :
    ClearCross (nextRoots T one) L (A++G++B) R := by
  intro x s t a cx rx l r clean lo hi
  obtain ⟨g,h⟩ := center_ten fa fb cx rx l r lo hi
  obtain ⟨z,rd⟩ := (frac_iff hb.prim (L++A) G (B++R)).mp fr
  let y := lineOf b hb.prim z
  have cy : (nextRoots T one).family.current y := ⟨b,hb,z,rfl⟩
  have ry : Reads (L++(A++G++B)++R) y (L.length+A.length) (L.length+A.length+G.length) := by
    simpa only [List.length_append,List.append_assoc] using rd
  have agr := rx.common ry (l:=a+39*x.p) (r:=a+49*x.p)
    (by omega) (by omega) (by omega) (by omega)
  have xy : x=y := by
    by_contra ne
    exact agr.no_clean_left cx cy ne le_rfl (by omega) ((x.clean_mul a 39).mpr clean)
  subst x
  have per : y.p = b.length := rfl
  let U := L++A
  let J := U.take s
  let X := U.drop s
  have e : J++X = U := List.take_append_drop _ _
  have sx : J.length=s := by
    rw [show J=U.take s from rfl,List.length_take,show U=L++A from rfl,List.length_append]
    omega
  have size := congrArg List.length e
  simp only [U,List.length_append] at size
  have fr' : FracPower b (X++G) := by
    refine (frac_iff hb.prim J _ (B++R)).mpr ⟨z,?_⟩
    rw [← List.append_assoc J X G,e,List.length_append,← Nat.add_assoc,← List.length_append,e]
    have run : Run (U++G++(B++R)) y s t := by
      simpa only [U,List.append_assoc] using rx
    simp only [U,List.length_append] at run ⊢
    refine ⟨by omega,?_,?_⟩
    · have := run.bound
      simp only [List.length_append] at this ⊢
      omega
    · intro i lo hi
      exact run.at_pos i (by omega) (by omega)
  have := guard (by omega) b hb rfl X ⟨J,e⟩ fr'
  omega

end Burnside253.Paths.WindowTurn

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
namespace Protect
variable {d₁ d₂ d₃ e₁ e₂ e₃ H B' : Wd m}
theorem clear_turn (mix : Mix T) (hn : 150 ≤ n)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (upper : U.length ≤ n*a.length+75*a.length)
    (hv : TurnCompl n a U V) :
    ClearSpans (nextRoots T (by omega)) P Q (T.can k (P++V++Q)) := by
  have pos : 1 ≤ n := by omega
  have sel : (withRoots T).Rel = Selection.nextRel T k := rfl
  have hp := rt.prim.length_pos
  rcases le_or_gt U.length (n*a.length + 11*a.length) with small|big
  · have large : 10*a.length ≤ U.length := by
      have := Nat.mul_le_mul_right a.length hn;omega
    rcases exact_cut hn rt can occ pre large hv with
      ⟨L,d₁,d₂,d₃,G,e₁,e₂,e₃,R,cut,ordinary,v₀,Y₀,p1⟩ | ⟨L,H,B,Y,res,tail,price,loss,info⟩

    · have res := cut.hres
      change (setData T (withRoots T)).can k _ = _ at res
      rw [setData_can_of_le T (withRoots T) le_rfl] at res
      refine ⟨L,d₃++G++e₃,R,by rw [res];simp only [List.append_assoc],
        ⟨_,cut.hL.symm⟩,⟨_,cut.hR.symm⟩,?_⟩
      have ld := grid_fit (one:=pos) (A:=d₃) ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
      have re := grid_fit (one:=pos) (A:=e₃) ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
      have sub : G <:+: V := ⟨d₂,e₁,cut.hv.symm⟩
      have pref : V <+: (List.replicate n (invRev a)).flatten :=
        ⟨invRev U,by rw [← S41.invRev_pow,← ordinary,FreeGroup.invRev_append,FreeGroup.invRev_invRev]⟩
      have vv : V = invRev (invRev V) := FreeGroup.invRev_invRev.symm
      rw [vv] at cut
      rcases le_total (11*a.length) G.length with len|len
      · exact (residual_wide (b:=76) (.inr ⟨mix,le_rfl⟩) hn sel rt can occ long ordinary cut len).clear
      have gd := (guard_one pos rt can occ ordinary large cut).1
      rw [← FreeGroup.invRev_length (L₁:=a)] at gd
      exact gd.clear ld re (show invRev a ∈ (nextRoots T pos).set from rt.inverse le_rfl)
        ⟨n,sub.trans pref.isInfix⟩ (by rw [FreeGroup.invRev_length];omega)
    obtain ⟨D₁,D₂,D₃,E₁,E₂,e,t,td,te,lp,cut,_⟩ := loss
    have f := grid_fit (one:=pos) (A:=D₃) ⟨_,_,_,td,.inr (.inr rfl)⟩
    have g := grid_fit (one:=pos) (A:=B) ⟨_,_,_,te,.inr (.inr rfl)⟩
    have left : L <+: P := ⟨e++D₁,by rw [lp,List.append_assoc]⟩
    have fit := (f.infix (show H <+: D₃ from ⟨_,cut.symm⟩).isInfix).append g
    rcases tail_exact pos rfl rt can occ pre large hv res tail with (s|⟨W,e,_,_,fw⟩)|⟨W,e,h⟩
    · exact ⟨L,H++B,Y,res,left,s,ClearCross.of_fit (fit.mono (by decide))⟩
    · rw [← nextRoots_eq T (withRoots T) pos rfl] at fw
      exact ⟨L,H++B++W,Q,by rw [res,e];simp only [List.append_assoc],left,List.suffix_refl _,
        ClearCross.of_fit (fit.append fw)⟩
    · have f := remainder (D:=withRoots T) pos rfl rt pre small e
      rw [← nextRoots_eq T (withRoots T) pos rfl] at f
      exact ⟨P,W,Q,res.trans h,List.prefix_refl _,List.suffix_refl _,ClearCross.of_fit (f.mono (by decide))⟩
  rcases hv with eq|eq
  · have := congrArg List.length eq
    rw [List.length_append,length_flatten_replicate] at this
    omega
  rw [eq] at can occ pre big upper
  simp only [List.length_append,length_flatten_replicate] at big upper
  have p : V <+: (List.replicate i a).flatten := by
    obtain ⟨Z,e⟩ := pre.trans (TowerFull.pow_prefix_le (Nat.le_add_left i n))
    rw [flatten_replicate_add,List.append_assoc] at e
    exact ⟨Z,List.append_cancel_left e⟩
  have tenV := S44b.prefix_pow_comparable (List.prefix_refl (List.replicate 10 a).flatten)
    p (by rw [length_flatten_replicate];omega)
  have old := (erase_old pos sel rt can tenV).1
  rw [T.ih6 k le_rfl _ old]
  obtain ⟨x,cx,per,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) pos sel)
    occ ((at_root sel pos).mpr rt) (show FracPower a _ from ⟨i,pre.isInfix⟩)
  have short := erase_run (d:=n) run (by rw [length_flatten_replicate,per])

  have seam : WideSeamAt 76 (nextRoots T pos) P V Q :=
    ⟨[],V,[],by simp,grid_empty,grid_empty,x,_,_,cx,short,by simp,by simp,by omega,by omega⟩
  exact ⟨P,V,Q,rfl,List.prefix_refl _,List.suffix_refl _,seam.clear⟩

end Protect
end Burnside253.Paths.Track

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn
open Burnside253.Step (withRoots)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L E R U M V X Z : Wd m}

theorem Origin.clear201 (h : Origin T L E R U M V) (mix : Mix T)
    (lb : 150 ≤ n) (left : L <+: X) (right : R <:+ Z) (free : FreeMod n T.Rel 10 k E) :
    CheapInput T one X Z (U++M++V) := by
  right
  rcases h with ⟨rfl,rfl,rfl⟩|⟨P,x,D,y,Q,a,W,l,r,_,_,_,_,_,can,rt,occ,over,upper,turn,eq,_⟩
  · have f : Sec72.Free (nextRoots T one).set 10 M :=
      fun b h => free.2 b h.prim (fun j _ hj => h.fresh j hj)
    refine ⟨U,M,V,rfl,left,right,ClearCross.of_fit ?_⟩
    intro b hb H sub fr
    have := Sec72.Free.bnd (nextRoots T one).rotate hb f H sub fr
    omega
  obtain ⟨i,pre⟩ := turn_phase (by omega) rfl rt occ turn
  have large : n*a.length ≤ (x++D++y).length+72*a.length := by
    rw [Nat.sub_mul] at over
    omega
  obtain ⟨A,G,B,word,p,q,seam⟩ := Track.Protect.clear_turn mix lb rt can occ pre large upper turn
  exact ⟨A,G,B,eq.symm.trans word,p.trans ((List.prefix_append _ _).trans (l.trans left)),
    q.trans ((List.suffix_append _ _).trans (r.trans right)),seam⟩

end Burnside253.Paths.Hub
end

-- Burnside253/QuietPiece
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.Track.Protect
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {X Z U M V : Wd m}

theorem DetailedShape.quietCenter (h : DetailedShape T one X Z U M V) :
    QuietCenter T one M := by
  have nil : Sec72.Free (nextRoots T one).set 10 [] := by
    intro b hb sub
    have z := sub.length_le
    have plen := hb.prim.length_pos
    rw [length_flatten_replicate,List.length_nil] at z
    omega
  rcases h with f|⟨P,x,E,y,Q,a,i,_,_,_,rt,_,_,_,_,detail⟩
  · exact ⟨[],M,[],by simp,nil,nil,.inl f⟩
  rcases detail with ⟨_,_,fr⟩|⟨v,d₁,d₂,d₃,G,e₁,e₂,e₃,v₀,Y,eq,comp,cut,_⟩|
      ⟨H,E,Y,eq,_,f₁,f₂,f₃,_⟩
  · exact ⟨[],M,[],by simp,nil,nil,.inr ⟨a,rt,fr⟩⟩
  · have h3 := selected_ih3 T (withRoots T) one rfl
    have sf := (setData T (withRoots T)).toTower.sideFree_zero k h3
    have ld := (BurnsideOdd.S72.tfree_iff _ _ _).mp (sf _ _ _ cut.triD).2.2
    have re := (BurnsideOdd.S72.tfree_iff _ _ _).mp (sf _ _ _ cut.triE).2.2
    rw [rt_eq T (withRoots T),← nextRoots_eq T (withRoots T) one rfl] at ld re
    refine ⟨d₃,G,e₃,eq,ld,re,.inr ⟨invRev a,rt.inverse le_rfl,?_⟩⟩
    exact ⟨n,d₂,e₁++invRev (x++E++y),by
      rw [← S41.invRev_pow,← comp];conv_rhs => rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,cut.hv,List.append_assoc _ e₁]⟩
  · exact ⟨H,E,Y,eq,f₁,f₃,.inl f₂⟩


#print axioms DetailedShape.quietCenter
end Burnside253.Paths.Track.Protect
end

-- Burnside253/SoftOneThree
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! Three consecutive complete marks in the visible middle. Each
free part forces its next cut before the end of the next mark, and
the periodic part alone cannot span two consecutive marks. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i j c s d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C b J K : Wd m}
    {O Y : Config m} {mark : CyclicMark T one W a P Q i}

structure ThreeMiddle (mark : CyclicMark T one W a P Q i) (O Y : Config m)
    (F G U M V : Wd m) (c s d : ℕ) : Prop where
  sl : GridSlice O.w Y.w c s d
  word : O.w=U++M++V
  eq : Y.w=F++ten W++G
  hw : Primitive W
  st : Stream12 T one W
  lo : F.length ≤ c
  hi : d ≤ F.length+10*W.length
  start : s ≤ U.length
  stop : s+(d-c) ≤ U.length+M.length
  count : 3 ≤ (mark.sheet F.length).whole (c+(U.length-s)) d

/-- Positions are in the source. The three cells are those indexed
by t, t+1 and t+2 in the target. -/
structure MiddleSplits (H : Grid) (c s d t l r : ℕ) : Prop where
  first : c ≤ H.lo t
  last : H.hi (t+2) ≤ d
  left : s+(H.lo t-c) < l ∧ l < s+(H.hi t-c)
  middle : l < s+(H.lo (t+1)-c) ∧ s+(H.hi (t+1)-c) < r
  right : s+(H.lo (t+2)-c) < r ∧ r < s+(H.hi (t+2)-c)

namespace ThreeMiddle
variable (h : ThreeMiddle mark O Y F G U M V c s d)
include h

theorem oneWindow : OneWindow T one U M V :=
  ⟨O,Y,c,s,d,F,W,G,a,P,Q,i,mark,h.sl,h.word,h.eq,h.hw,h.st,h.lo,h.hi,h.start,h.stop,
    le_trans (by decide) h.count,.inr h.count⟩

theorem where_three :
    let H := mark.sheet F.length
    let t := H.starts (c+(U.length-s))
    t+2 < H.size ∧ c ≤ H.lo t ∧ H.hi (t+2) ≤ d ∧ U.length ≤ s+(H.lo t-c) := by
  let H := mark.sheet F.length
  let z := c+(U.length-s)
  have num : 3 ≤ H.whole z d := h.count
  unfold Grid.whole at num
  obtain ⟨_,early,_⟩ := (H.contains_iff (a:=z) (b:=d) (i:=H.starts z)).mpr ⟨le_rfl,by omega⟩
  have fit := H.ends_spec.mp (show H.starts z+2 < H.ends d by omega)
  exact ⟨fit.1,(Nat.le_add_right _ _).trans early,fit.2,
    by change U.length ≤ s+(H.lo (H.starts z)-c);unfold z at early ⊢;omega⟩

theorem not_periodic : ¬SoftFraction T M := by
  intro frac
  let H := mark.sheet F.length
  let t := H.starts (c+(U.length-s))
  obtain ⟨_,front,back,start⟩ := h.where_three
  have f₁ : H.hi (t+1) ≤ H.lo (t+2) := next_cell H (t+1)
  have f₂ : H.lo (t+2) ≤ H.hi (t+2) := Nat.le_add_right _ _
  have off := h.sl.frac_piece mark h.eq h.word h.hw h.hi frac front
    (f₁.trans (f₂.trans back)) start
  have stop := h.stop
  change U.length+M.length < s+(H.hi (t+1)-c) at off
  change H.hi (t+2) ≤ d at back
  omega

theorem between (mid : M=D++J++K) (fd : Sec72.Free (nextRoots T one).set 10 D)
    (fk : Sec72.Free (nextRoots T one).set 10 K) :
    let H := mark.sheet F.length
    let t := H.starts (c+(U.length-s))
    (U++D).length < s+(H.hi t-c) ∧ s+(H.lo (t+2)-c) < (U++D++J).length := by
  let H := mark.sheet F.length
  let t := H.starts (c+(U.length-s))
  obtain ⟨ok,front,back,start⟩ := h.where_three
  have nxt : H.hi t ≤ H.lo (t+1) := next_cell H t
  have nxt' : H.hi (t+1) ≤ H.lo (t+2) := next_cell H (t+1)
  have bound (r : ℕ) : H.lo r ≤ H.hi r := Nat.le_add_right ..
  have pos := h.sl.free_piece (L:=U) (R:=J++K++V) (j:=t) mark h.eq
    (by simp only [h.word,mid,List.append_assoc]) fd
    (lt_trans (show t < t+2 by omega) ok) front
    (nxt.trans ((bound _).trans (nxt'.trans ((bound _).trans back)))) start
  refine ⟨by rw [List.length_append];exact pos,?_⟩
  by_contra! bad
  have endp := h.sl.free_piece (L:=U++D++J) (R:=V) (j:=t+2) mark h.eq
    (by simp only [h.word,mid,List.append_assoc]) fk ok
    (front.trans ((bound _).trans (nxt.trans ((bound _).trans nxt')))) back bad
  have stop := h.stop
  rw [mid] at stop
  change _ < s+(H.hi (t+2)-c) at endp
  change H.hi (t+2) ≤ d at back
  simp only [List.length_append] at stop endp
  omega

theorem not_threeFree : ¬ ThreeFree T one M := by
  rintro ⟨D,J,K,mid,fd,fj,fk⟩
  let H := mark.sheet F.length
  let t := H.starts (c+(U.length-s))
  obtain ⟨ok,front,back,_⟩ := h.where_three
  obtain ⟨first,last⟩ := h.between mid fd fk
  have nxt : H.hi t ≤ H.lo (t+1) := next_cell H t
  have nxt' : H.hi (t+1) ≤ H.lo (t+2) := next_cell H (t+1)
  have bound (r : ℕ) : H.lo r ≤ H.hi r := Nat.le_add_right ..
  have endp := h.sl.free_piece (L:=U++D) (R:=K++V) (j:=t+1) mark h.eq
    (by simp only [h.word,mid,List.append_assoc]) fj
    (lt_trans (by exact Nat.lt_succ_self _) ok) (front.trans ((bound _).trans nxt))
    (nxt'.trans ((bound _).trans back))
    (first.le.trans (Nat.add_le_add_left (Nat.sub_le_sub_right nxt _) _))
  have le := (Nat.add_le_add_left (Nat.sub_le_sub_right nxt' c) s).trans last.le
  rw [List.length_append] at le
  exact endp.not_ge le

theorem split_periodic (mid : M=D++J++K) (fd : Sec72.Free (nextRoots T one).set 10 D)
    (fk : Sec72.Free (nextRoots T one).set 10 K) (root : Selection.Root T k b)
    (fr : FracPower b J) :
    let H := mark.sheet F.length
    let t := H.starts (c+(U.length-s))
    MiddleSplits H c s d t (U++D).length (U++D++J).length ∧
      J.length < 12*b.length := by
  let H := mark.sheet F.length
  let t := H.starts (c+(U.length-s))
  obtain ⟨_,front,back,_⟩ := h.where_three
  obtain ⟨first,last⟩ := h.between mid fd fk
  change c ≤ H.lo t at front
  change H.hi (t+2) ≤ d at back
  change (U++D).length < s+(H.hi t-c) at first
  change s+(H.lo (t+2)-c) < (U++D++J).length at last
  have nxt : H.hi t ≤ H.lo (t+1) := next_cell H t
  have nxt' : H.hi (t+1) ≤ H.lo (t+2) := next_cell H (t+1)
  have bound (r : ℕ) : H.lo r ≤ H.hi r := Nat.le_add_right ..
  have left : (U++D).length < s+(H.lo (t+1)-c) :=
    lt_of_lt_of_le first (Nat.add_le_add_left (Nat.sub_le_sub_right nxt _) _)
  have right : s+(H.hi (t+1)-c) < (U++D++J).length :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le_sub_right nxt' _) _) last
  have wj : O.w = U++D++J++(K++V) := by simp only [h.word,mid,List.append_assoc]
  have hi := h.sl.frac_piece (j:=t+1) mark h.eq wj h.hw h.hi (.inr ⟨_,root,fr⟩)
    (front.trans ((bound _).trans nxt)) back left.le
  rw [←List.length_append] at hi
  change (U++D++J).length < s+(H.hi (t+2)-c) at hi
  have lo : s+(H.lo t-c) < (U++D).length := by
    by_contra! f
    have endp := h.sl.frac_piece (j:=t) mark h.eq wj h.hw h.hi (.inr ⟨_,root,fr⟩)
      front (nxt'.trans ((bound _).trans back)) f
    rw [←List.length_append] at endp
    exact endp.not_ge right.le
  refine ⟨⟨front,back,⟨lo,first⟩,⟨left,right⟩,⟨last,hi⟩⟩,?_⟩
  obtain ⟨v,rd⟩ := (frac_iff root.prim (U++D) J (K++V)).mp fr
  rw [←wj] at rd
  have cx : (nextRoots T one).family.current (lineOf b root.prim v) := ⟨_,root,v,rfl⟩
  rw [List.length_append] at hi
  obtain ⟨y,cy,per,read⟩ := h.sl.transfer cx rd (by omega) (by omega)
  have := h.lo
  have := h.hi
  have short := stream_short (c:=12) (Stream12.short h.st) h.eq cy read (by omega) (by omega)
  change y.p = b.length at per
  omega

end ThreeMiddle
end Burnside253.Paths.Track
end

-- Burnside253/SoftOneMirror
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Reversal does not preserve the initial phase of the seam.
Rotate by the length of its complement before using the same
two-triangle description from the other end. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

theorem SeamCuts.mirror (h : SeamCuts T P W Q a U M V) (pos : 1 ≤ n)
    (rt : Selection.Root T k a) :
    ∃ b, Selection.Root T k b ∧ b.length=a.length ∧
      SeamCuts T (invRev Q) (invRev W) (invRev P) b (invRev V) (invRev M) (invRev U) := by
  obtain ⟨d₁,d₂,d₃,J,e₁,e₂,e₃,eq,cut,mid⟩ := h
  let B := d₂++J++e₁
  have ri := rt.inverse le_rfl
  refine ⟨(invRev a).rotate B.length,ri.rotate pos le_rfl _,by rw [List.length_rotate,FreeGroup.invRev_length],
    invRev e₂,invRev e₁,invRev e₃,invRev J,invRev d₂,invRev d₁,invRev d₃,?_,?_,?_⟩
  · have rev : invRev e₁++invRev J++invRev d₂ = invRev B := by
      simp only [B,FreeGroup.invRev_append,List.append_assoc]
    rw [rev,FreeGroup.invRev_invRev,←L515.pow_rotate ri.prim.length_pos,
      ←S41.invRev_pow,←eq,FreeGroup.invRev_append,FreeGroup.invRev_invRev]
    exact (List.rotate_append_length_eq ..).symm
  · refine ⟨by rw [cut.hR,FreeGroup.invRev_append],by rw [cut.hL,FreeGroup.invRev_append],
      rfl,?_,?_,?_,?_⟩
    · have e := cut.hres
      change (setData T (withRoots T)).can k _ = _ at e ⊢
      rw [setData_can_of_le T (withRoots T) le_rfl] at e ⊢
      have hh := congrArg invRev e
      rw [← T.ih7 k le_rfl] at hh
      simpa only [FreeGroup.invRev_append,List.append_assoc] using hh
    · intro bad
      apply cut.hne
      simpa using congrArg invRev bad
    · exact (setData T (withRoots T)).toTower.tri_invRev (i:=k) (by simp) cut.triE
    · exact (setData T (withRoots T)).toTower.tri_invRev (i:=k) (by simp) cut.triD
  · simp only [mid,FreeGroup.invRev_append,List.append_assoc]

theorem ExactShape.mirror (h : ExactShape T one X Z U M V) :
    ExactShape T one (invRev Z) (invRev X) (invRev V) (invRev M) (invRev U) := by
  rcases h with (nil|⟨a,rt,fr⟩) | ⟨D,J,K,mid,fd,fj,fk⟩ |
    ⟨P,x,E,y,Q,a,i,px,yq,small,rt,_,can,occ,cuts⟩
  · exact .inl (.inl (by rw [nil];rfl))
  · exact .inl (.inr ⟨_,rt.inverse le_rfl,fracPower_invRev fr⟩)
  · have rev {A : Wd m} (f : Sec72.Free (nextRoots T one).set 10 A) :
        Sec72.Free (nextRoots T one).set 10 (invRev A) :=
      S72.free_invRev (Rt:=(nextRoots T one).set)
        (fun _ hr => (show Selection.Root T k _ from hr).inverse le_rfl) f
    exact .inr (.inl ⟨_,_,_,by simp only [mid,FreeGroup.invRev_append,List.append_assoc],
      rev fk,rev fj,rev fd⟩)
  obtain ⟨b,rb,per,cuts'⟩ := cuts.mirror one rt
  have eq : invRev (x++E++y) = invRev y++invRev E++invRev x := by
    simp only [FreeGroup.invRev_append,List.append_assoc]
  rw [eq] at cuts'
  refine .inr (.inr ⟨invRev Q,invRev y,invRev E,invRev x,invRev P,b,n,
    ?_,?_,?_,rb,?_,?_,?_,cuts'⟩)
  · simpa only [FreeGroup.invRev_append] using prefix_invRev_of_suffix yq
  · simpa only [FreeGroup.invRev_append] using S71d.invRev_suffix_of_prefix px
  · obtain ⟨small,left,right⟩ := small
    constructor
    · rw [←nextRoots_eq T (withRoots T) one rfl] at small ⊢
      exact next_inv_fit T one small
    simp only [List.length_append,FreeGroup.invRev_length,per] at left right ⊢
    constructor <;> omega
  · obtain ⟨_,_,_,_,_,_,_,e,_⟩ := cuts'
    exact ⟨_,e⟩
  · rw [←eq]
    simpa only [FreeGroup.invRev_append,List.append_assoc] using T.invRev_mem_can le_rfl can
  · rw [←eq]; exact reverse_occ one rfl occ

end Burnside253.Paths.Track
end

-- Burnside253/SoftOneResult
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i j c s d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C b J K : Wd m}
    {O Y : Config m} {mark : CyclicMark T one W a P Q i}

structure TwoSeam (T : TowerFull m n 10 0 (k : ℕ∞)) (X Z U M V : Wd m) where
  P : Wd m
  x : Wd m
  E : Wd m
  y : Wd m
  Q : Wd m
  b : Wd m
  d₁ : Wd m
  d₂ : Wd m
  d₃ : Wd m
  J : Wd m
  e₁ : Wd m
  e₂ : Wd m
  e₃ : Wd m
  px : P++x <+: X
  yq : y++Q <:+ Z
  mid : Fits (roots (withRoots T) n) 62 E
  room : ((x++E).length + 65*b.length ≤ n*b.length ∧
      (E++y).length + 65*b.length ≤ n*b.length)
  root : Selection.Root T k b
  can : P++(x++E++y)++Q ∈ T.Can k
  occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q
  axis : (x++E++y) ++ invRev (d₂++J++e₁) = (List.replicate n b).flatten
  cut : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 P Q (d₂++J++e₁)
    U d₁ d₂ d₃ J e₁ e₂ e₃ V
  parts : M=d₃++J++e₃

theorem ThreeMiddle.type2 (h : ThreeMiddle mark O Y F G U M V c s d)
    (shape : ExactShape T one X Z U M V) : Nonempty (TwoSeam T X Z U M V) := by
  rcases shape with lit|side|⟨L,x,E,y,R,b,i,px,yq,mid,root,_,can,occ,d₁,d₂,d₃,J,e₁,e₂,e₃,axis,cut,parts⟩
  · exact (h.not_periodic lit).elim
  · exact (h.not_threeFree side).elim
  exact ⟨⟨L,x,E,y,R,b,d₁,d₂,d₃,J,e₁,e₂,e₃,px,yq,mid.1,mid.2,root,can,occ,axis,cut,parts⟩⟩

namespace TwoSeam
variable (r : TwoSeam T X Z U M V)
theorem power : invRev (List.replicate n r.b).flatten =
    r.d₂++r.J++r.e₁++invRev (r.x++r.E++r.y) := by
  rw [←r.axis,FreeGroup.invRev_append,FreeGroup.invRev_invRev]

theorem periodic : FracPower (invRev r.b) (r.d₂++r.J++r.e₁) := by
  refine ⟨n,(show _ <+: _ from ⟨invRev (r.x++r.E++r.y),?_⟩).isInfix⟩
  rw [←S41.invRev_pow,r.power]

theorem splits (h : ThreeMiddle mark O Y F G U M V c s d) :
    let H := mark.sheet F.length
    let t := H.starts (c+(U.length-s))
    MiddleSplits H c s d t (U++r.d₃).length (U++r.d₃++r.J).length ∧
      r.J.length < 12*r.b.length := by
  have h' := h.split_periodic r.parts (soft_side ⟨_,_,_,r.cut.triD,.inr (.inr rfl)⟩)
    (soft_side ⟨_,_,_,r.cut.triE,.inr (.inr rfl)⟩) (r.root.inverse le_rfl)
    (Sec72.fracPower_infix r.periodic (List.infix_append_right.trans List.infix_append_left))
  rwa [FreeGroup.invRev_length] at h'

theorem lengths (one : 1 ≤ n) :
    r.d₂.length < 10*r.b.length ∧ r.e₁.length < 10*r.b.length := by
  have rt : invRev r.b ∈ (nextRoots T one).set := r.root.inverse le_rfl
  have fd : Sec72.Free (nextRoots T one).set 10 r.d₂ := soft_side ⟨_,_,_,r.cut.triD,.inr (.inl rfl)⟩
  have fe : Sec72.Free (nextRoots T one).set 10 r.e₁ := soft_side ⟨_,_,_,r.cut.triE,.inl rfl⟩
  have l := Sec72.Free.bnd (nextRoots T one).rotate rt fd _ (List.infix_refl _)
    (Sec72.fracPower_infix r.periodic (List.infix_append_left.trans List.infix_append_left))
  have t := Sec72.Free.bnd (nextRoots T one).rotate rt fe _ (List.infix_refl _)
    (Sec72.fracPower_infix r.periodic List.infix_append_right)
  rw [FreeGroup.invRev_length] at l t
  exact ⟨l,t⟩

theorem cost (h : ThreeMiddle mark O Y F G U M V c s d) :
    n*r.b.length < (r.x++r.E++r.y).length+32*r.b.length := by
  have size := congrArg List.length r.axis
  simp only [List.length_append,FreeGroup.invRev_length,length_flatten_replicate] at size
  simp only [List.length_append]
  have := (r.splits h).2
  obtain ⟨_,_⟩ := r.lengths one
  omega

theorem wide (h : ThreeMiddle mark O Y F G U M V c s d)
    (lb : 233 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T) :
    31*r.b.length < r.x.length ∧ 31*r.b.length < r.y.length := by
  have fu : FracPower r.b (r.x++r.E++r.y) := ⟨n,(show _ <+: _ from ⟨_,r.axis⟩).isInfix⟩
  have size := r.cost h
  have fl := (TailChart.fixed_strip (by omega) left).2.infix r.px.isInfix
  have fr := (TailChart.fixed_strip (by omega) right).2.infix r.yq.isInfix
  have root : r.b ∈ roots (withRoots T) n := by
    rw [←nextRoots_eq T (withRoots T) one rfl];exact r.root
  have l := fl r.b root r.x List.infix_append_right
    (Sec72.fracPower_infix fu (List.infix_append_left.trans List.infix_append_left))
  have m' := r.mid r.b root r.E (List.infix_refl _)
    (Sec72.fracPower_infix fu (List.infix_append_right.trans List.infix_append_left))
  have ry := fr r.b root r.y List.infix_append_left (Sec72.fracPower_infix fu List.infix_append_right)
  rw [List.length_append,List.length_append] at size
  rw [Nat.add_mul] at l ry
  have := Nat.mul_le_mul_right r.b.length lb
  constructor <;> omega

end TwoSeam
end Burnside253.Paths.Track
end

-- Burnside253/SoftProtectCombined
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! The refined cuts also certify the one-sided tests. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
namespace Protect

theorem DetailedShape.exact_shape (h : DetailedShape T one X Z U M V) :
    ExactShape T one X Z U M V := by
  rcases h with free|⟨P,x,E,y,Q,a,i,px,yq,fit,rt,pre,old,occ,_,det⟩
  · exact .inr (.inl ⟨[],M,[],by simp,soft_nil,free,soft_nil⟩)
  rcases det with ⟨_,_,fr⟩ | ⟨v,d₁,d₂,d₃,H,e₁,e₂,e₃,v₀,Y,mid,hv,cut,_⟩ |
    ⟨H,B,Y,mid,_,hf,bf,yf,_⟩
  · exact .inl (.inr ⟨_,rt,fr⟩)
  · have eq := cut.hv
    subst v
    exact .inr (.inr ⟨P,x,E,y,Q,a,i,px,yq,fit,rt,pre,old,occ,_,_,_,_,_,_,_,hv,cut,mid⟩)
  exact .inr (.inl ⟨_,_,_,mid,hf,bf,yf⟩)

end Protect
end Burnside253.Paths.Track
end

-- Burnside253/SoftCases
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! The three possible middle counts are 0, 2 and 3.
Package all equality data for the first two cases. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain entry live State)
open Windows.Terminal (endOK back delta)
open Square (Bar Span)
variable {m n k i j N s t u v q c d π l r b e L c' π' f : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {O Y O' Y' : Config m} {p p' : ℕ → ℕ} {A B : Chain} {x : State}
    {g : Cube T (withRoots T) one N p O}
    {P Q a W F G X Z U M V R D : Wd m} {H H' : Grid}
    {mark : CyclicMark T one W a P Q i}
variable {b' : ℕ}

def Giving (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (X U : Wd m)
    (H : Grid) (q c π d b : ℕ) : Prop :=
  Donor T one X U c π d H ∧
    ((BothSplits H q b c ∧ H.whole c d=2) ∨ (c=q ∧ 4 ≤ H.whole c d))

def LevelZero (mark : CyclicMark T one W a P Q i)
    (X Z U M V D R F G : Wd m) (c π c' π' d e b b' : ℕ) : Prop :=
  let H := mark.sheet F.length
  let J := mark.rev.sheet (invRev G).length
  H.whole d (R.length-e) = 0 ∧ Sec72.Free (nextRoots T one).set 10 M ∧
  π < U.length ∧ π' < V.length ∧
  CutsInside H c d (R.length-e) (R.length-c') 1 ∧
  H.ends b+J.ends b'+8=H.size ∧
  ((Giving T one X U H F.length c π d b ∧
    ¬ArmReader T one (invRev Z) (invRev V) ∧
    Receiving T one (invRev Z) (invRev D) J (invRev G).length c' π' e b') ∨
   (Giving T one (invRev Z) (invRev V) J (invRev G).length c' π' e b' ∧
    ¬ArmReader T one X U ∧ Receiving T one X D H F.length c π d b))

def LevelTwo (mark : CyclicMark T one W a P Q i)
    (X Z U M V D R F G : Wd m) (c π c' π' d e b b' : ℕ) : Prop :=
  let H := mark.sheet F.length
  let J := mark.rev.sheet (invRev G).length
  H.whole d (R.length-e) = 2 ∧ ¬Sec72.Free (nextRoots T one).set 10 M ∧
  π < U.length ∧ π' < V.length ∧
  ¬ArmReader T one X U ∧ ¬ArmReader T one (invRev Z) (invRev V) ∧
  CutsInside H c d (R.length-e) (R.length-c') 3 ∧
  H.ends b+J.ends b'+8=H.size ∧
  Receiving T one X D H F.length c π d b ∧
  Receiving T one (invRev Z) (invRev D) J (invRev G).length c' π' e b'

def LevelThree (mark : CyclicMark T one W a P Q i)
    (X Z U M V D R F G : Wd m) (c π c' π' d e : ℕ) : Prop :=
  let H := mark.sheet F.length
  H.whole d (R.length-e) = 3 ∧
  ¬ArmReader T one X U ∧ ¬ArmReader T one (invRev Z) (invRev V) ∧
  (π < U.length ∨ π' < V.length) ∧
  (π < U.length → ThreeMiddle mark (plain D) (plain R) F G U M V c π (R.length-e)) ∧
  (π' < V.length → ThreeMiddle mark.rev (plain (invRev D)) (plain (invRev R))
    (invRev G) (invRev F) (invRev V) (invRev M) (invRev U) c' π' (R.length-d)) ∧
  (U.length ≤ π → Far T one (invRev D) (D.length-π)) ∧
  (V.length ≤ π' → Far T one D (D.length-π'))

namespace Spread
variable (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
include h
local notation "H₁" => mark.sheet F.length
local notation "H₂" => mark.rev.sheet (List.length (invRev G))

theorem inv_eq : invRev R = invRev G++ten (invRev W)++invRev F := by
  simp only [h.eq,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]

theorem endp' : R.length-c ≤ (invRev G).length+10*(invRev W).length := by
  have len : R.length=F.length+10*W.length+G.length := by
    rw [h.eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  have := h.low
  rw [FreeGroup.invRev_length,FreeGroup.invRev_length]
  omega

theorem three (shape : SoftShape T one X Z U M V)
    (no : ¬ArmReader T one X U ∧ ¬ArmReader T one (invRev Z) (invRev V))
    (count : (H₁).whole d (R.length-e)=3) :
    LevelThree mark X Z U M V D R F G c π c' π' d e := by
  obtain ⟨lo,hi,ord,early,late⟩ := h.zone
  have west := h.west
  have len := h.len
  have bound := h.order
  refine ⟨count,no.1,no.2,h.at_least_one shape,?_,?_,?_,?_⟩
  · intro arm
    refine ⟨h.slice.reduce_end (by omega) (by omega),h.word,h.eq,h.hw,h.st,h.low,
      le_trans (by omega) h.endp,arm.le,late,?_⟩
    rw [←h.cuts.1,count]
  · intro arm
    refine ⟨h.reverse.reduce_end (by omega) (by omega),?_,h.inv_eq,S41.primitive_invRev h.hw,
      stream12_back h.st,?_,le_trans (by omega) h.endp',?_,?_,?_⟩
    · change invRev D = _
      simp only [h.word,FreeGroup.invRev_append,List.append_assoc]
    · rw [FreeGroup.invRev_length];exact h.high
    · rw [FreeGroup.invRev_length];exact arm.le
    · have := h.cuts.1
      have := h.east
      rw [FreeGroup.invRev_length,FreeGroup.invRev_length]
      omega
    rw [(show (invRev V).length=V.length from FreeGroup.invRev_length),←h.cuts.2,←h.room.same,count]
  · intro gone
    have := (h.room.absent no.2 (by have := h.cuts.1;omega) count.le).1
    apply h.wallL.resolve_left
    intro cut
    rw [cut,sheet_zero] at this
    omega
  intro gone
  have := (h.room.reverse.absent no.1 (by have := h.cuts.2;omega)
    (h.room.same.symm.trans count).le).1
  apply h.wallR.resolve_left
  intro cut
  rw [cut,←(show (invRev G).length=G.length from FreeGroup.invRev_length),sheet_zero] at this
  omega

end Spread
end Burnside253.Paths.Track
end

-- Burnside253/SoftOneBridge
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain entry live State)
open Windows.Terminal (endOK back delta)
open Square (Bar Span)
variable {m n k i j N s t u v q c d π l r b e L c' π' f : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {O Y O' Y' : Config m} {p p' : ℕ → ℕ} {A B : Chain} {x : State}
    {g : Cube T (withRoots T) one N p O}
    {P Q a W F G X Z U M V R D : Wd m} {H H' : Grid}
    {mark : CyclicMark T one W a P Q i}
variable {b' : ℕ}

/-- The inherited cut is in the interior of I, followed by three
whole cells. All lengths other than the final turn are output
coordinates. The final prefix belongs to the original word D. -/
structure OneReturn (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X U D : Wd m) (H : Grid) (q c π L d b : ℕ) : Prop where
  cut : d = c+(U.length-π)
  arm : π < U.length
  no : ¬ArmReader T one X U
  edge : H.lo (H.ends d) < d ∧ d < H.hi (H.ends d)
  idx : H.ends d + 3 < H.size
  first : c ≤ H.lo (H.ends d)
  last : H.hi (H.ends d+3) ≤ L
  receives : Receiving T one X D H q c π d b
  clear : ∀ l r, Marks.marked (nextRoots T one).family D l r → π ≤ l →
    π+(H.lo (H.ends d+2)-c) < l
  result : ∃ K a, Sec72.Free (nextRoots T one).set 10 K ∧
    Protect.ReturnAt T (U++K) a X D (π+(H.hi (H.ends d)-c))

theorem Room.chosen {A₁ A₂ : Prop} (h : Room H H' L c c' d e b b' A₁ A₂)
    (num : H.whole d (L-e)=3) :
    H.ends b+3 ≤ H.starts d ∨ H'.ends b'+3 ≤ H'.starts e := by
  have := h.total
  have := h.reverse.space
  rw [h.mirror.middle (by omega)] at num
  omega

end Burnside253.Paths.Track
end

-- Burnside253/SoftProtectFrame
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! A window containing exactly two complete middle marks. The split
marks at both ends determine the reverse comparison without casework
on the number of interior cuts. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
open Protect
variable {c π c' π' d e l r j t b b' : ℕ} {S H J K : Wd m}
    {mark : CyclicMark T one W a P Q i}

structure FourData (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (D U M V : Wd m) (e l r : ℕ) : Prop where
  edge : e ≤ l
  start : U.length ≤ l
  prohibit : ¬SoftFraction T M
  first : ∀ L B R, D=L++B++R → Sec72.Free (nextRoots T one).set 10 B →
    L.length ≤ l → L.length+B.length < r
  last : ∀ L B, D=L++B++V → Sec72.Free (nextRoots T one).set 10 B → r < L.length
  width : ∀ B J K b, M=B++J++K → Selection.Root T k b → FracPower b J → J.length < 12*b.length

namespace Spread
variable (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
include h

theorem two_frame (lv : LevelTwo mark X Z U M V D R F G c π c' π' d e b b') :
    let H := mark.sheet F.length
    let J := mark.rev.sheet (invRev G).length
    let u := H.ends d
    let v := J.ends e
    let l := π+(H.lo (u+1)-c)
    let r := π+(H.hi (u+1)-c)
    FourData T one D U M V (π+(H.hi u-c)) l r ∧
      c' ≤ J.lo v ∧ J.hi (v+2) ≤ R.length-c ∧ v+2 < J.size ∧
      l+(π'+(J.hi (v+2)-c'))=D.length ∧ r+(π'+(J.lo (v+2)-c'))=D.length := by
  let H := mark.sheet F.length
  let J := mark.rev.sheet (invRev G).length
  let u := H.ends d
  let v := J.ends e
  obtain ⟨count,_,arm,arm',n₁,n₂,inside,_⟩ := lv
  obtain ⟨da,db,ca,cb,idx,_⟩ := h.room.balanced ⟨n₁,n₂⟩ count
  have other := h.room.reverse.inside db.ge da.ge cb ca
    (t:=2) (by rw [←h.room.mirror.size,Nat.add_comm (J.starts e)];exact idx)
  have ind : u+3 < H.size := inside.index
  have vis : c ≤ H.lo u := inside.low
  have finish : H.hi (u+3) ≤ R.length-c' := inside.high
  have first : d < H.hi u := inside.first.2
  have last : H.lo (u+3) < R.length-e := inside.last.1
  have ind' : v+3 < J.size := other.index
  have vis' : c' ≤ J.lo v := other.low
  have finish' : J.hi (v+3) ≤ R.length-c := other.high
  have sharp : u+1+(v+2)+1 = H.size := by
    change H.starts d=u+1 at ca
    change J.starts e=v+1 at cb
    rw [ca,cb] at idx
    change u+1+(v+1)+2=H.size at idx
    omega
  obtain ⟨p,q⟩ := h.room.mirror.at_pair (u+1) (v+2) sharp
  change H.lo (u+1)+J.hi (v+2)=R.length at p
  change H.hi (u+1)+J.lo (v+2)=R.length at q
  have h0 : H.hi u ≤ H.lo (u+1) := next_cell H u
  have h1 : H.hi (u+1) ≤ H.lo (u+2) := next_cell H (u+1)
  have h2 : H.hi (u+2) ≤ H.lo (u+3) := next_cell H (u+2)
  have j0 : J.hi v ≤ J.lo (v+1) := next_cell J v
  have j1 : J.hi (v+1) ≤ J.lo (v+2) := next_cell J (v+1)
  have j2 : J.hi (v+2) ≤ J.lo (v+3) := next_cell J (v+2)
  have a0 : H.lo u ≤ H.hi u := Nat.le_add_right .. 
  have a1 : H.lo (u+1) ≤ H.hi (u+1) := Nat.le_add_right ..
  have a2 : H.lo (u+2) ≤ H.hi (u+2) := Nat.le_add_right ..
  have a3 : H.lo (u+3) ≤ H.hi (u+3) := Nat.le_add_right ..
  have b0 : J.lo v ≤ J.hi v := Nat.le_add_right ..
  have b1 : J.lo (v+1) ≤ J.hi (v+1) := Nat.le_add_right ..
  have b2 : J.lo (v+2) ≤ J.hi (v+2) := Nat.le_add_right ..
  have b3 : J.lo (v+3) ≤ J.hi (v+3) := Nat.le_add_right ..
  have fit := h.west
  have dl := h.len
  have bound := h.order
  obtain ⟨_,_,_,begin',end'⟩ := h.zone
  have l : U.length ≤ π+(H.lo (u+1)-c) := by omega
  have r : π+(H.hi (u+2)-c) ≤ U.length+M.length := by omega
  change FourData T one D U M V (π+(H.hi u-c)) (π+(H.lo (u+1)-c)) (π+(H.hi (u+1)-c)) ∧
    c' ≤ J.lo v ∧ J.hi (v+2) ≤ R.length-c ∧ v+2 < J.size ∧
    π+(H.lo (u+1)-c)+(π'+(J.hi (v+2)-c'))=D.length ∧
    π+(H.hi (u+1)-c)+(π'+(J.lo (v+2)-c'))=D.length
  refine ⟨⟨by omega,l,?_,?_,?_,?_⟩,vis',by omega,by omega,by omega,by omega⟩


  · intro fr
    exact (GridSlice.frac_piece (O:=plain D) (Y:=plain R) (j:=u+1) h.slice mark h.eq
      h.word h.hw h.endp fr (by change c ≤ H.lo (u+1);omega)
      (by change H.hi (u+2) ≤ R.length-c';omega) l).not_ge r
  · intro L B Z word free le
    exact GridSlice.free_piece (O:=plain D) (Y:=plain R) (j:=u+1) h.slice mark h.eq
      word free (by change u+1 < H.size;omega)
      (by change c ≤ H.lo (u+1);omega) (by change H.hi (u+1) ≤ R.length-c';omega) le
  · intro L B word free
    by_contra! bad
    have big := GridSlice.free_piece (O:=plain D) (Y:=plain R) (j:=u+2) h.slice mark h.eq
      word free (by change u+2 < H.size;omega)
      (by change c ≤ H.lo (u+2);omega) (by change H.hi (u+2) ≤ R.length-c';omega)
      (by change L.length ≤ π+(H.lo (u+2)-c);omega)
    change L.length+B.length < π+(H.hi (u+2)-c) at big
    rw [word,List.length_append,List.length_append] at dl
    omega
  intro B J' K z mid rt fr
  obtain ⟨w,rd⟩ := (frac_iff rt.prim (U++B) J' (K++V)).mp fr
  have eq : D=U++B++J'++(K++V) := by simp only [h.word,mid,List.append_assoc]
  rw [←eq] at rd
  have cx : (nextRoots T one).family.current (lineOf z rt.prim w) := ⟨_,rt,w,rfl⟩
  rw [mid,List.length_append,List.length_append] at dl
  rw [List.length_append] at rd
  obtain ⟨y,cy,per,read⟩ := h.slice.transfer cx rd (by omega) (by omega)
  have := h.low
  have := h.endp
  have short := stream_short (c:=12) (Stream12.short h.st) h.eq cy read (by omega) (by omega)
  change y.p=z.length at per
  omega

end Spread
end Burnside253.Paths.Track
end

-- Burnside253/SoftProtectTwo
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Equation (15) for exactly two whole marks in a non-free middle.
Both orientations use the strict end of the actual split mark. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
open Protect
variable {c π c' π' d e l r j t b b' : ℕ} {S H J K : Wd m}
    {mark : CyclicMark T one W a P Q i}

def AtShoulder (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X U D : Wd m) (t : ℕ) : Prop :=
  ∃ K a, Sec72.Free (nextRoots T one).set 10 K ∧ ReturnAt T (U++K) a X D t

end Burnside253.Paths.Track
end

-- Burnside253/SoftProtectReturn
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Use the far split mark as the third complete mark of the copy.
The two-middle case then has the same clearance as the three-middle
case, provided the right endpoint of the copy is used. -/

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain entry live State)
open Windows.Terminal (endOK back delta)
open Square (Bar Span)
variable {m n k i j N s t u v q c d π l r b e L c' π' f : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {O Y O' Y' : Config m} {p p' : ℕ → ℕ} {A B : Chain} {x : State}
    {g : Cube T (withRoots T) one N p O}
    {P Q a W F G X Z U M V R D : Wd m} {H H' : Grid}
    {mark : CyclicMark T one W a P Q i}
variable {b' : ℕ}


theorem AtShoulder.complete
    (cuts : CutsInside (mark.sheet F.length) c d r L 3)
    (cut : d = c+(U.length-π)) (arm : π < U.length) (no : ¬ArmReader T one X U)
    (receiver : Receiving T one X D (mark.sheet F.length) F.length c π d b)
    (sl : GridSlice D R c π L) (st : Stream12 T one W) (hw : Primitive W)
    (eq : R=F++ten W++G) (lo : F.length ≤ c) (hi : L ≤ F.length+10*W.length)
    (back : AtShoulder T one X U D (π+((mark.sheet F.length).hi ((mark.sheet F.length).ends d)-c))) :
    OneReturn T one X U D (mark.sheet F.length) F.length c π L d b := by
  let H := mark.sheet F.length
  refine ⟨cut,arm,no,cuts.first,cuts.index,cuts.low,cuts.high,receiver,?_,back⟩
  intro u v mk past
  have late := GridSlice.raw_exit (O:=plain D) (Y:=plain R) sl st eq lo hi mk past
  obtain ⟨z,hit,rfl,rfl⟩ := mk
  have data := Marks.mem_iff.mp hit
  apply lt_of_not_ge
  intro bad
  have more : H.lo (H.ends d) ≤ H.lo (H.ends d+2) :=
    (Nat.le_add_right _ _).trans ((next_cell H _).trans
      ((Nat.le_add_right _ _).trans (next_cell H _)))
  exact sl.soft_blocked (Y:=plain R) (j:=H.ends d+2) mark hw eq hi (cuts.low.trans more)
    cuts.high data.current data.run.toReads bad
    ((Nat.add_le_add_left (Nat.sub_le_sub_right cuts.high _) _).trans late.le)

theorem OneReturn.extend (h : OneReturn T one X U D H q c π L d b) (le : L ≤ l) :
    OneReturn T one X U D H q c π l d b :=
  ⟨h.cut,h.arm,h.no,h.edge,h.idx,h.first,h.last.trans le,h.receives,h.clear,h.result⟩

end Burnside253.Paths.Track
end

-- Burnside253/DonorTailBase
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The common tail of the two operands, read from their outer ends.
The first alternative is the actual old product triangle. The second
keeps the last turn in the prepared case, so its cuts are literal. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {j p : ℕ} {K H J Y S : Wd m} {z : Line (Fin m × Bool)}

def DonorShape (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X Z U M V : Wd m) : Prop :=
  (∃ D₁ D₂ K, T.toTower.Tri k D₁ D₂ M ∧
    Sec72.Free (nextRoots T one).set 10 D₁ ∧ Sec72.Free (nextRoots T one).set 10 D₂ ∧
    X=U++D₁++K ∧ Z=invRev K++D₂++V ∧ FreeGroup.reduce (X++Z)=(U++D₁)++(D₂++V)) ∨
  (∃ P x E y Q a, P++x <+: X ∧ y++Q <:+ Z ∧ Fits (roots (withRoots T) n) 62 E ∧
    Selection.Root T k a ∧ FracPower a (x++E++y) ∧
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q ∧
    SoftParts T P (x++E++y) Q a U M V)

/-- In this statement the second operand and its arm are already
inverted, while the middle word is in the donor's orientation. -/
def TailWitness (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X Z U M V : Wd m) (p j : ℕ) : Prop :=
  ∃ D F K, Sec72.Free (nextRoots T one).set 10 D ∧ Sec72.Free (nextRoots T one).set 10 F ∧
    U++D++K <+: X ∧ V++F++K <+: Z ∧
    FreeGroup.reduce ((U++D)++invRev (V++F)) = (U++D)++invRev (V++F) ∧
    T.toTower.cls k M = T.toTower.cls k (D++invRev F) ∧
    21*p ≤ K.length ∧ (U++D++K).length ≤ j

namespace DonorTail

/-- The leftmost clean position in the donor reading limits contact
with the old root even when that root is clipped in the operand. -/
theorem clean_end {z : Line (Fin m × Bool)} {j : ℕ}
    (cz : (nextRoots T one).family.current z) (r : Reads X z i j) (early : i < P.length)
    (fixed : P++x <+: X)
    (mx : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (root : Selection.Root T k a) (pw : FracPower a (x++E++y))
    (wide : 11*a.length ≤ x.length)
    {t : ℕ} (clean : z.clean t) (late : t+45*z.p ≤ j)
    (sep : (∀ y, (nextRoots T one).family.current y → z ≠ y → ∀ s d, Match z y s d → d < 3*z.p)) :
    t+42*z.p < P.length := by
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
    have small := sep u cu (Ne.symm ne) _ _ agree.symm
    omega
  subst z
  have := run.contains rd' (by simp only [List.length_append];omega) (by omega)
  omega

/-- Either the tail ends here, or one more free side separates it
from the old seam blocker. The seam itself can start inside the tail. -/
def EndBound (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X U D K : Wd m) : Prop :=
  X=U++D++K ∨ ∃ A, Sec72.Free (nextRoots T one).set 10 A ∧ U++D++K++A <+: X ∧
    ∀ {z : Line (Fin m × Bool)} {i j}, (nextRoots T one).family.current z →
      Reads X z i j → i < U.length → ∀ t, z.clean t → t+45*z.p ≤ j →
      (∀ y, (nextRoots T one).family.current y → z ≠ y → ∀ s d, Match z y s d → d < 3*z.p) →
      t+42*z.p < (U++D++K++A).length

structure Common (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X Z U M V D F K : Wd m) : Prop where
  fd : Sec72.Free (nextRoots T one).set 10 D
  ff : Sec72.Free (nextRoots T one).set 10 F
  first : U++D++K <+: X
  second : V++F++K <+: Z
  reduced : FreeGroup.reduce ((U++D)++invRev (V++F)) = (U++D)++invRev (V++F)
  cls : T.toTower.cls k M = T.toTower.cls k (D++invRev F)
  left : EndBound T one X U D K
  right : EndBound T one Z V F K

theorem Common.mirror (w : Common T one X Z U M V D F K) :
    Common T one Z X V (invRev M) U F D K := by
  refine ⟨w.ff,w.fd,w.second,w.first,?_,?_,w.right,w.left⟩
  · have e := congrArg invRev w.reduced
    rw [←FreeGroup.reduce_invRev,FreeGroup.invRev_append,FreeGroup.invRev_invRev] at e
    exact e
  rw [T.toTower.cls_invRev,w.cls,←T.toTower.cls_invRev,FreeGroup.invRev_append,FreeGroup.invRev_invRev]

theorem following (cut : L++A <+: X)
    (free : Sec72.Free (nextRoots T one).set 10 A)
    (cost : ∀ l r, i ≤ l → r ≤ j → Geometry.Side (nextRoots T one).family X l r →
      2*r ≤ 2*l+5*p)
    (lo : i ≤ L.length) : 2*min j (L.length+A.length) ≤ 2*L.length+5*p := by
  obtain ⟨R,e⟩ := cut
  apply cost _ _ lo (min_le_left ..)
  rw [←e]
  intro u cu a t line endp
  exact side_of_free (nextRoots T one) free L R u cu a t line (endp.trans (min_le_right ..))

theorem Common.witness (w : Common T one X Z U M V D F K)
    (cz : (nextRoots T one).family.current z) (rd : Reads X z i j)
    (early : i < U.length) (near : U.length < i+12*z.p) (long : ∃ t, z.clean t ∧ t+45*z.p ≤ j ∧ U.length < t+11*z.p)
    (cost : (∀ y, (nextRoots T one).family.current y → z ≠ y → ∀ s d, Match z y s d → d < 3*z.p) ∧
      ∀ s, i ≤ s → s+2*z.p ≤ j → z.clean s →
      ¬ Geometry.Side (nextRoots T one).family X s (s+2*z.p)) : TailWitness T one X Z U M V z.p j := by
  obtain ⟨t,clean,late,near_t⟩ := long
  have pos := z.pos
  have aligned {B H : Wd m} {s : ℕ} (cut : B++H <+: X)
      (free : Sec72.Free (nextRoots T one).set 10 H) (clean' : z.clean s)
      (lo : i ≤ s) (start : B.length ≤ s) (bound : s+2*z.p ≤ j) :
      B.length+H.length < s+2*z.p := by
    by_contra! bad
    apply cost.2 s lo bound clean'
    obtain ⟨R,e⟩ := cut
    rw [←e]
    intro u cu a h l r
    exact side_of_free (nextRoots T one) free B R u cu a h (start.trans l) (r.trans bad)
  have first := aligned ((List.prefix_append _ _).trans w.first) w.fd
    ((z.clean_mul t 11).mpr clean) (by omega) (by omega) (by omega)
  have enough : 21*z.p ≤ K.length := by
    rcases w.left with e|⟨A,fa,seen,stop⟩
    · have endp := rd.bound
      rw [e,List.length_append,List.length_append] at endp
      omega
    have last := stop cz rd early t clean late cost.1
    by_contra! short
    have second := aligned seen fa ((z.clean_mul t 34).mpr clean)
      (by omega) (by simp only [List.length_append];omega) (by omega)
    simp only [List.length_append] at second last
    omega
  let J := K.take (21*z.p)
  have size : J.length=21*z.p := by rw [show J=K.take _ by rfl,List.length_take,Nat.min_eq_left enough]
  have part (B : Wd m) : B++J <+: B++K :=
    ⟨K.drop (21*z.p),by unfold J;rw [List.append_assoc,List.take_append_drop]⟩
  exact ⟨D,F,J,w.fd,w.ff,(part _).trans w.first,(part _).trans w.second,
    w.reduced,w.cls,size.ge,by rw [List.length_append,List.length_append,size];omega⟩

end DonorTail
end Burnside253.Paths.Track
end

-- Burnside253/SoftOneClip
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain entry live State)
open Windows.Terminal (endOK back delta)
open Square (Bar Span)
variable {m n k i j N s t u v q c d π l r b e L c' π' f : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {O Y O' Y' : Config m} {p p' : ℕ → ℕ} {A B : Chain} {x : State}
    {g : Cube T (withRoots T) one N p O}
    {P Q a W F G X Z U M V R D : Wd m} {H H' : Grid}
    {mark : CyclicMark T one W a P Q i}
variable {b' : ℕ}

open Cube (patch)
variable {z N' : ℕ}
/-- The last cell I₀ untouched at a clipped end and the split cell I
yield two disjoint gates. We keep the exact position of the first
gate and the bound on the far edge of the second. -/
theorem GridSlice.last_two (sl : GridSlice D R c π L)
    (cells : Cells R P H) (sub : U <+: P)
    (left : 2 ≤ H.whole c d) (idx : H.ends d < H.size) (edge : H.hi (H.ends d) ≤ L) :
    ∃ A B C, D=A++U++B++U++C ∧ A.length = π+(H.lo (H.ends d-1)-c) ∧
      (A++U++B++U).length ≤ π+(H.hi (H.ends d)-c) := by
  let j := H.ends d-1
  unfold Grid.whole at left
  have succ : j+1 = H.ends d := by unfold j;omega
  have lo := ((H.contains_iff (a:=c) (b:=d) (i:=j)).mpr ⟨by omega,by omega⟩).2.1
  have old : H.starts (H.lo j)=j := by
    apply le_antisymm
    · exact Nat.le_of_not_gt (fun gt => Nat.lt_irrefl _ (H.starts_spec.mp gt).2)
    by_contra! bad
    have := H.starts_spec.mpr ⟨show H.starts (H.lo j) < H.size by omega,
      show H.lo (H.starts (H.lo j)) < H.lo j by
        unfold Grid.lo
        have := Nat.mul_lt_mul_of_pos_right bad (H.pos.trans_le H.fits)
        exact Nat.add_lt_add_left this _⟩
    omega
  have ok := H.ends_spec.mpr ⟨idx,edge⟩
  have small : 2 ≤ H.whole (H.lo j) L := by rw [Grid.whole,old];omega
  have stop : H.lo j ≤ L :=
    ((H.contains_iff (a:=c) (b:=L) (i:=j)).mpr ⟨by omega,by omega⟩).2.2.trans'
      (Nat.le_add_right _ _)
  obtain ⟨A,B,C,w,len,far⟩ := (sl.crop lo stop).initial_two cells sub small
  rw [old,Nat.sub_self,add_zero] at len
  rw [old,succ] at far
  have ord : H.lo j ≤ H.hi (H.ends d) := by
    rw [←succ]
    exact (Nat.le_add_right _ _).trans ((next_cell H j).trans (Nat.le_add_right _ _))
  exact ⟨_,_,_,w,len,by omega⟩

theorem Index.is_mark (ix : Index (nextRoots T one) N p O) (on : On N z) :
    Marks.marked (nextRoots T one).family O.w (O.s z).start (O.s z).stop := by
  obtain ⟨u,hit,sp,_⟩ := ix.label on
  rw [sp]
  exact ⟨u,hit,rfl,(Nat.add_sub_of_le (Marks.mem_iff.mp hit).run.order).symm⟩

/-- The last mark beginning before the clipped copy is followed
by both gates, and no next mark starts before the end of I. -/
theorem OneReturn.clipped (h : OneReturn T one X U O.w (mark.sheet F.length) F.length c π L d b)
    (sl : GridSlice O.w R c π L) (eq : R = F++ten W++G)
    (ix : Index (nextRoots T one) N p O) [fw : Directed ix] (clip : c=F.length)
    (on : On N z) (prev : (O.s z).start < π) :
    let H := mark.sheet F.length
    ∃ u A B C v, On N u ∧ z ≤ u ∧ (O.s u).start < π ∧ Selection.Root T k v ∧
      O.w=A++ten v++B++ten v++C ∧ (O.s u).stop ≤ A.length ∧ π ≤ A.length ∧
      (A++ten v).length ≤ π+(H.hi (H.ends d-1)-c) ∧
      (A++ten v++B++ten v).length ≤ π+(H.hi (H.ends d)-c) ∧
      (On N (u+1) → π+(H.hi (H.ends d)-c) < (O.s (u+1)).start) := by
  let H := mark.sheet F.length
  have left : 2 ≤ H.whole c d ∧ ∀ l r, eitherMark (nextRoots T one) O.w X l r →
      r ≤ π+(H.lo (H.ends d-1)-c) ∨ π+(H.hi (H.ends d-1)-c) ≤ l := by
    rcases h.receives with ⟨⟨_,lt,_⟩,_⟩ | ⟨_,counts⟩
    · omega
    exact counts
  have num : H.ends d + 3 < H.size := h.idx
  have ord (j : ℕ) : H.hi j ≤ H.hi (j+1) := (next_cell H j).trans (Nat.le_add_right _ _)
  have last : H.hi (H.ends d) ≤ L :=
    (ord _).trans ((ord _).trans ((ord _).trans h.last))
  obtain ⟨v,root,_,E,_,_,text⟩ := mark.phase_root
  obtain ⟨A,B,C,w,len,high⟩ := sl.last_two (mark.cells eq) (show ten v <+: P from ⟨E,text.symm⟩)
    left.1 (show H.ends d < H.size by omega) last
  let S := (Finset.range (N+1)).filter (fun i => 0 < i ∧ (O.s i).start < π)
  have hit : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le on.2),on.1,prev⟩
  let u := S.max' ⟨_,hit⟩
  obtain ⟨mem,good,lt⟩ := Finset.mem_filter.mp (S.max'_mem ⟨_,hit⟩)
  have live : On N u := ⟨good,Nat.le_of_lt_succ (Finset.mem_range.mp mem)⟩
  have stop := (left.2 _ _ (.inl (ix.is_mark live))).resolve_right (by
    change (O.s u).start < π at lt
    omega)
  refine ⟨u,A,B,C,v,live,Finset.le_max' S z hit,lt,root,w,stop.trans len.ge,
    (Nat.le_add_right _ _).trans len.ge,?_,high,?_⟩
  · have j : c ≤ H.lo (H.ends d - 1) := by
      have count := left.1
      unfold Grid.whole at count
      exact ((H.contains_iff (a:=c) (b:=d) (i:=H.ends d-1)).mpr ⟨by omega,by omega⟩).2.1
    have width : H.width = P.length := (mark.cells eq).width
    have le := (show ten v <+: P from ⟨E,text.symm⟩).length_le
    change (A++ten v).length ≤ π+(H.hi (H.ends d-1)-c)
    change A.length = π+(H.lo (H.ends d-1)-c) at len
    rw [List.length_append,len,Grid.hi];omega
  intro next
  have lb : π ≤ (O.s (u+1)).start := by
    by_contra! bad
    have m' : u+1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le next.2),next.1,bad⟩
    exact Nat.not_succ_le_self u (Finset.le_max' S _ m')
  exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le_sub_right ((ord _).trans (next_cell H _)) _) _)
    (h.clear _ _ (ix.is_mark next) lb)

/-- The statement needed at a clipped end, on two actual cubes. The
whole marked list before z is the same in the two words. The assumption
prev specifies any site beginning before the copy. -/
theorem OneReturn.pair {f : Cube T (withRoots T) one N' p' O'}
    (h : OneReturn T one O'.w U O.w (mark.sheet F.length) F.length c π L d b)
    (sl : GridSlice O.w R c π L) (eq : R = F++ten W++G)
    (ix : Index (nextRoots T one) N p O) [fw : Directed ix] (iy : Index (nextRoots T one) N' p' O') [fy : Directed iy]
    (clip : c=F.length) (on : On N z) (prev : (O.s z).start < π)
    (pre : U <+: O'.w) (src : U <+: O.w)
    (st : Stream12 T one W) (hi : L ≤ F.length+10*W.length) :
    ∃ u K a A B C, z ≤ u ∧ ReturnPair g f u (U++K).length ∧
      (∀ l s, g.w (patch u l s false) u = g.w (patch u l s true) u) ∧
      Ready T (withRoots T) (U++K) A B a C ∧ O'.w=U++K++A++B ∧
      21*a.length ≤ A.length ∧ ReturnGap (nextRoots T one) O'.w π (U++K).length 22 ∧
      (O.s u).start < π ∧
      ∃ Q v, Selection.Root T k v ∧ Q++ten v <+: U++K ∧
      (O'.s u).stop ≤ Q.length ∧ π ≤ (Q++ten v).length ∧
      (On N' (u+1) → (Q++ten v).length ≤ (O'.s (u+1)).start) := by
  obtain ⟨u,Q,D,E,v,live,zu,early,rv,w,stop,lo,before,len,next⟩ := h.clipped sl eq ix clip on prev
  have flat := g.barrier_flat live w rv rv stop (fun act => len.trans (next act).le)
  have e : O.w = Q++ten v++(D++ten v++E) := by simp only [w,List.append_assoc]
  obtain ⟨H,turned,late⟩ := g.single_barrier live e rv stop true
  have ew : (g.v (patch u false true false)).w = H++D++ten v++E := by
    simp only [turned,List.append_assoc]
  obtain ⟨K,a,free,A,B,C,P',J,Z,old,large,_,ready,corr,back,fit⟩ := h.result
  have head : Q++ten v++D++ten v <+: P' := by
    have raw := List.prefix_iff_eq_take.mp (show Q++ten v++D++ten v <+: O.w from ⟨E,w.symm⟩)
    have same := congrArg (List.take (Q++ten v++D++ten v).length) back
    rw [List.take_take,List.take_take,Nat.min_eq_left len] at same
    exact List.prefix_iff_eq_take.mpr (raw.trans same)
  have pair := g.return_pair f ix iy live w ew (stop.trans (by simp only [List.length_append];omega))
    (by rw [List.length_append];omega) rv ready corr old head
  have cut := h.cut
  have ar := h.arm
  have bound : d ≤ L := by
    have early := h.edge.2
    have endp := h.last
    let I := mark.sheet F.length
    have ord (j : ℕ) : I.hi j ≤ I.hi (j+1) := (next_cell I j).trans (Nat.le_add_right _ _)
    exact early.le.trans ((ord _).trans ((ord _).trans ((ord _).trans endp)))
  have gap := GridSlice.return_gap (Y:=plain R) (O:=O) (d:=d) sl pre src
    (by omega) bound st eq clip.ge hi
  have tail : Geometry.Side (nextRoots T one).family O'.w U.length (U++K).length := by
    rw [old,List.length_append]
    simpa only [List.append_assoc] using side_of_free (nextRoots T one) free U (A++B)
  let I := mark.sheet F.length
  have untouched : 2 ≤ I.whole c d ∧ ∀ l r, eitherMark (nextRoots T one) O.w O'.w l r →
      r ≤ π+(I.lo (I.ends d-1)-c) ∨ π+(I.hi (I.ends d-1)-c) ≤ l := by
    rcases h.receives with ⟨⟨_,lt,_⟩,_⟩ | ⟨_,counts⟩
    · omega
    exact counts
  have num := untouched.1
  unfold Grid.whole at num
  have older := (I.ends_spec.mp (show I.ends d-1 < I.ends d by omega)).2
  change (Q++ten v).length ≤ π+(I.hi (I.ends d-1)-c) at before
  have bound' : (Q++ten v).length ≤ U.length := by omega
  have prefix' : Q++ten v <+: U := List.prefix_of_prefix_length_le
    (show Q++ten v <+: O.w from ⟨_,e.symm⟩) src bound'
  refine ⟨_,_,_,_,_,_,zu,pair,flat,ready,old,large,gap.append (ReturnGap.side tail),early,
    Q,v,rv,prefix'.trans (List.prefix_append _ _),?_,by rw [List.length_append];omega,?_⟩
  · rw [←(pair.marks _ live.1 le_rfl).1];exact stop
  intro act
  by_contra! bad
  have first := (untouched.2 _ _ (.inr (iy.is_mark act))).resolve_right (by omega)
  have wid : I.lo (I.ends d-1) < I.hi (I.ends d-1) := Nat.lt_add_of_pos_right I.pos
  have prevStart : c ≤ I.lo (I.ends d-1) :=
    ((I.contains_iff (a:=c) (b:=d) (i:=I.ends d-1)).mpr ⟨by omega,by omega⟩).2.1
  obtain ⟨_,ea⟩ := pre
  obtain ⟨_,eb⟩ := src
  obtain ⟨real,same,_⟩ := iy.prefix_site ix ea.symm eb.symm act (by omega)
  have nx := next real
  rw [same] at bad
  simp only [List.length_append] at len bad
  omega

end Burnside253.Paths.Track
end

-- Burnside253/DonorTailOrigin
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Strengthen the actual witness by retaining the rank-k triangle if
there was no preparation turn. It is not enough that all three sides
are 10-free in this branch. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

theorem DonorShape.soft (h : DonorShape T one X Z U M V) : SoftShape T one X Z U M V := by
  rcases h with ⟨B,C,K,tri,fb,fc,xz,zz,red⟩|h
  · exact .inl ⟨_,_,_,fun b hb => tri.2.2.1.2 b hb.prim (fun j _ hj => hb.fresh j hj),fb,fc,xz,zz,red⟩
  exact .inr h

end Burnside253.Paths.Track
end
