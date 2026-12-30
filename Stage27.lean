module
public import CyclicBase
public import Foundations
public import Stage05
public import Stage07
public import Stage09
public import Stage11
public import Stage12
public import Stage14
public import Stage15

@[expose] public section

-- Burnside253/FastTailCuts
section
-- Modified for the 253 project, Dec 2026. See CHANGES.md. GPL-3.0-only.


namespace BurnsideOdd

variable {m n τ δ : ℕ} {R : ℕ∞}

namespace TowerFull
theorem cuts_exposed209 (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i) (hτn : τ ≤ n)
    {a L u R v : Wd m} {N : ℕ}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1)) (hA : L ++ u ++ R ∈ T.Can i)
    (hmL : ∀ (L₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → ¬ FracPower a ([c] ++ u))
    (hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), R = [c] ++ R₀ → ¬ FracPower a (u ++ [c]))
    (hu : u <+: (List.replicate N a).flatten) (hτu : τ * a.length ≤ u.length)
    (hv : TurnCompl n a u v) :
    (∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', u ++ FreeGroup.invRev v = (List.replicate n a).flatten ∧ (∃ Y, L' ++ D₃ ++ v' ++ E₁ ++ FreeGroup.invRev u ++ Y ∈ T.Can i) ∧ T.toTower.TurnT2 i L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') ∨
    (∃ L' D₁ D₃' E₃ Rt, T.toTower.TurnT3 i a u L R v L' D₁ D₃' E₃ Rt ∧
      ∃ D₂ D₃ v₀ Y, T.TurnP1 i a L L' D₁ D₂ D₃ v₀ Y ∧ D₃' <+: D₃) ∨
    (∃ L' E₃ Rt, T.toTower.TurnT4 i a u L R v L' E₃ Rt) := by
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
      have exposed : A₁ ++ D₃ ++ v' ++ E₁ ++ FreeGroup.invRev u ++ FreeGroup.invRev Y ∈ T.Can i := by
        have h := P.hZ
        have hw := congrArg FreeGroup.invRev ht
        rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev, ← hv'] at hw
        rw [← hw] at h
        simpa only [List.append_assoc] using h
      exact ⟨A₁, D₁, D₂, D₃, v', E₁, E₂, E₃, B', (hv.resolve_right (by intro eq; have := congrArg List.length eq; rw [List.length_append,length_flatten_replicate] at this; omega)),
        ⟨_,exposed⟩,⟨P.hL, hRE, hvD, by rw [hres, hA'e], hv'ne, P.tri, triE⟩⟩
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
      rcases Nat.lt_or_ge e.length D₃.length with hD | hD
      · left
        have heD : e <:+ D₃ :=
          List.suffix_of_suffix_length_le (by rw [hAe]; exact List.suffix_append _ _)
            (List.suffix_append _ _) hD.le
        obtain ⟨D₃', hD₃'⟩ := heD
        have hne : D₃' ≠ [] := by
          intro h
          rw [h, List.nil_append] at hD₃'
          rw [hD₃'] at hD
          exact lt_irrefl _ hD
        have hA'e : A' = A₁ ++ D₃' := by
          rw [← hD₃', ← List.append_assoc] at hAe
          exact (List.append_cancel_right hAe).symm
        exact ⟨A₁, D₁, D₃', E₃, B', ⟨by rw [hres, hA'e], P.hL, hne,
          ⟨D₂, D₃, e, P.tri, hD₃'.symm⟩, ⟨E₁, E₂, triE⟩, tail⟩, D₂,D₃,v₀,Y,P,_,hD₃'⟩
      · right
        have hDe : D₃ <:+ e :=
          List.suffix_of_suffix_length_le (List.suffix_append _ _)
            (by rw [hAe]; exact List.suffix_append _ _) hD
        obtain ⟨e', he'⟩ := hDe
        have hA1 : A₁ = A' ++ e' := by
          rw [← he', ← List.append_assoc] at hAe
          exact List.append_cancel_right hAe
        have hpreL : A' <+: L := by
          rw [P.hL, hA1, List.append_assoc]
          exact List.prefix_append _ _
        exact ⟨A', E₃, B', ⟨hres, hpreL, ⟨E₁, E₂, triE⟩, tail⟩⟩
  ·
    right
    have hpv : FreeGroup.invRev v₀ <+: u :=
      S44b.prefix_pow_comparable P.inv_v₀ hu (by rw [FreeGroup.invRev_length]; omega)
    obtain ⟨s, hs⟩ := hpv
    have hsl : v₀.length + s.length = u.length := by
      have := congrArg List.length hs
      rw [List.length_append, FreeGroup.invRev_length] at this
      exact this
    obtain ⟨x, A', E₁, E₂, E₃, B', triE, hPE, hQE, hc⟩ := P.caseB hi hpre hA hs.symm
    have hres : T.can i (L ++ v ++ R) = A' ++ E₃ ++ B' := hcanv.trans hc
    have tail : TurnTail n τ a u R B' :=
      ⟨s, ⟨_, hs⟩, Or.inr (by omega), ⟨FreeGroup.invRev x ++ E₂, hQE.symm⟩⟩
    have hsuf : E₁ ++ x <:+ A₁ ++ D₃ := by
      rw [hPE, List.append_assoc]
      exact List.suffix_append _ _
    rcases Nat.lt_or_ge (E₁ ++ x).length D₃.length with hD | hD
    · left
      have heD : E₁ ++ x <:+ D₃ :=
        List.suffix_of_suffix_length_le hsuf (List.suffix_append _ _) hD.le
      obtain ⟨D₃', hD₃'⟩ := heD
      have hne : D₃' ≠ [] := by
        intro h
        rw [h, List.nil_append] at hD₃'
        rw [hD₃'] at hD
        exact lt_irrefl _ hD
      have hA'e : A' = A₁ ++ D₃' := by
        have h' : (A₁ ++ D₃') ++ (E₁ ++ x) = A' ++ (E₁ ++ x) := by
          rw [List.append_assoc, hD₃', hPE, List.append_assoc]
        exact (List.append_cancel_right h').symm
      exact ⟨A₁, D₁, D₃', E₃, B', ⟨by rw [hres, hA'e], P.hL, hne,
        ⟨D₂, D₃, E₁ ++ x, P.tri, hD₃'.symm⟩, ⟨E₁, E₂, triE⟩, tail⟩, D₂,D₃,v₀,Y,P,_,hD₃'⟩
    · right
      have hDe : D₃ <:+ E₁ ++ x :=
        List.suffix_of_suffix_length_le (List.suffix_append _ _) hsuf hD
      obtain ⟨e', he'⟩ := hDe
      have hA1 : A₁ = A' ++ e' := by
        have h' : A₁ ++ D₃ = (A' ++ e') ++ D₃ := by
          rw [hPE, List.append_assoc, ← he', List.append_assoc]
        exact List.append_cancel_right h'
      have hpreL : A' <+: L := by
        rw [P.hL, hA1, List.append_assoc]
        exact List.prefix_append _ _
      exact ⟨A', E₃, B', ⟨hres, hpreL, ⟨E₁, E₂, triE⟩, tail⟩⟩


end TowerFull
end BurnsideOdd
end

-- Burnside253/SoftOpposite
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Two portions of the same periodic seam have a common factor
of length d as soon as their available starting positions together
outnumber the phases of the seam. The two factors cannot then
carry opposite orientations of a primitive cyclically reduced word. -/
namespace Burnside253.Paths.Track
open BurnsideOdd
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {a b x y : Wd m}

private theorem align_circle (a : Wd m) (ha : 0 < a.length) (r s : ℕ) :
    ∃ u, u < a.length ∧ ∀ i, pw a (r+(u+i)) = pw a (s+i) := by
  let v := a.length-r%a.length+s
  refine ⟨v%a.length,Nat.mod_lt _ ha,fun i => ?_⟩
  have lt := Nat.mod_lt r ha
  have e : r%a.length+v = s+a.length := by unfold v; omega
  unfold pw
  have ee : (r+v%a.length)%a.length = s%a.length := by
    rw [Nat.add_mod_mod,← Nat.mod_add_mod r a.length v,e,Nat.add_mod_right]
  rw [← Nat.add_assoc,← Nat.mod_add_mod (r+v%a.length) a.length i,ee,Nat.mod_add_mod]

theorem seam_factor {d : ℕ} (ha : Primitive a) (fx : FracPower a x) (fy : FracPower a y)
    (lx : d ≤ x.length) (ly : d ≤ y.length)
    (room : a.length+2*d ≤ x.length+y.length+1) :
    ∃ z, z <:+: x ∧ z <:+: y ∧ z.length=d := by
  obtain ⟨r,rx⟩ := fx.letters
  obtain ⟨s,ry⟩ := fy.letters
  obtain ⟨u,lt,eq⟩ := align_circle a ha.length_pos r s
  have pos : ∃ i j, i+d ≤ x.length ∧ j+d ≤ y.length ∧
      ∀ t, pw a (r+(i+t)) = pw a (s+(j+t)) := by
    by_cases h : u+d ≤ x.length
    · exact ⟨u,0,h,by omega,by simpa only [Nat.zero_add] using eq⟩
    refine ⟨0,a.length-u,by omega,by omega,fun t => ?_⟩
    rw [←eq,show r+(u+(a.length-u+t)) = r+(0+t)+a.length by omega,pw_add_length]
  obtain ⟨i,j,li,lj,same⟩ := pos
  have e : (x.drop i).take d = (y.drop j).take d := by
    apply List.ext_getElem?
    intro t
    by_cases h : t < d
    · rw [List.getElem?_take_of_lt h,List.getElem?_take_of_lt h,
        List.getElem?_drop,List.getElem?_drop,rx _ (by omega),ry _ (by omega),same]
    rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
      List.getElem?_eq_none (by rw [List.length_take]; omega)]
  refine ⟨(x.drop i).take d,(List.take_prefix _ _).isInfix.trans
    (List.drop_suffix _ _).isInfix,?_,by rw [List.length_take,List.length_drop]; omega⟩
  rw [e]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem opposite (ha : Primitive a) (hb : Primitive b) (red : CycRed b)
    (lt : a.length < 10*b.length)
    (fx : FracPower a x) (fy : FracPower a y)
    (rx : FracPower b x) (ry : FracPower b (invRev y))
    (lx : 9*b.length ≤ x.length) (ly : 9*b.length ≤ y.length) : False := by
  obtain ⟨z,zx,zy,len⟩ := seam_factor (d:=b.length) ha fx fy (by omega) (by omega) (by omega)
  obtain ⟨i,e⟩ := Sec72.eq_rotate_pow_of_frac (k:=1) (Sec72.fracPower_infix rx zx) (by omega)
  obtain ⟨j,f⟩ := Sec72.eq_rotate_pow_of_frac (k:=1)
    (Sec72.fracPower_infix ry (S41.infix_invRev zy)) (by rw [FreeGroup.invRev_length]; omega)
  simp only [List.replicate_one,List.flatten_singleton] at e f
  apply Hub.rotate_ne_invRev hb red i j
  rw [←e,←f,FreeGroup.invRev_invRev]

theorem two_orientations {X Y : Wd m}
    (ha : Selection.Root T k a) (hb : Selection.Root T k b)
    (ax : FracPower a X) (bx : FracPower b X)
    (ay : FracPower (invRev a) Y) (by' : FracPower b Y)
    (longX : 9*b.length ≤ X.length) (longY : 9*b.length ≤ Y.length)
    (sum : 20*b.length ≤ X.length+Y.length) : False := by
  have hn : 1 ≤ n := by
    by_contra! z
    have e : n = 0 := by omega
    subst n
    apply ha.fresh 0 (Nat.zero_le _)
    rw [T.ih3_zero];exact Set.mem_singleton _
  have upper {a X : Wd m} (ha : Selection.Root T k a)
      (ax : FracPower a X) (bx : FracPower b X) (longX : 10*b.length ≤ X.length) :
      a.length < 10*b.length := by
    by_contra! wide
    let Z := X.take (10*b.length)
    have len : Z.length = 10*b.length := by unfold Z; rw [List.length_take]; omega
    have inf : Z <:+: X := (List.take_prefix _ _).isInfix
    obtain ⟨i,e⟩ := Sec72.eq_rotate_pow_of_frac (Sec72.fracPower_infix bx inf) len
    obtain ⟨j,pref⟩ := S41.fracPower_cycle (Sec72.fracPower_infix ax inf) (by omega)
    rw [e] at pref
    exact (hb.rotate hn le_rfl i).excludes ha ⟨j,pref.isInfix⟩
  have lt : a.length < 10*b.length := by
    by_cases big : 10*b.length ≤ X.length
    · exact upper ha ax bx big
    simpa using upper (ha.inverse le_rfl) ay by' (by omega)
  have fa := fracPower_invRev ay
  rw [FreeGroup.invRev_invRev] at fa
  exact opposite ha.prim hb.prim hb.red lt ax fa bx
    (by rwa [FreeGroup.invRev_invRev]) longX (by rwa [FreeGroup.invRev_length])

end Burnside253.Paths.Track
end

-- Burnside253/WindowTurn
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! First two forms of the two-sided preparation of a product. All
bounds below are in letters. Fits and Strip use doubled measures. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k d i j q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {F : Roots (Fin m × Bool)} {x y : Line (Fin m × Bool)}
    {a P U Q L G R X Y V S : Wd m}

/-- Bound just the part of a reading inside a prescribed factor. -/
theorem inside (fit : Fits F.set d U) (cy : F.family.current y)
    (read : Reads (P++U++Q) y i j) :
    2*(min j (P.length + U.length) - max i P.length) ≤ d*y.p := by
  let s := max i P.length
  let t := min j (P.length+U.length)
  change 2*(t-s) ≤ _
  by_cases h : s ≤ t
  swap
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),mul_zero]
    omega
  obtain ⟨z,cz,per,align⟩ := F.translate cy P.length 0
  have part : Reads U z (s-P.length) (t-P.length) := by
    refine ⟨by omega,by unfold t;omega,?_⟩
    intro l lo hi
    dsimp only [s,t] at lo hi
    rw [← at_middle P U Q (by omega),read.at_pos _ (by omega) (by omega),← align,Nat.zero_add]
  have := Marks.reading_fit fit cz part
  rw [per] at this
  have : P.length ≤ s := le_max_right _ _
  omega

/-- If the long central run fits the output budget, any other line
can use at most one flank and less than eleven of its own periods. -/
theorem fit_run (left : Fits F.set d P) (right : Fits F.set d Q)
    (cx : F.family.current x) (run : Run (P++U++Q) x P.length (P.length+U.length))
    (large : 11*x.p ≤ U.length) (bound : 2*U.length ≤ (d+22)*x.p) :
    Fits F.set (d+22) (P++U++Q) := by
  intro b hb W h f
  obtain ⟨A,B,e⟩ := h
  obtain ⟨r,read⟩ := (frac_iff (F.primitive b hb) A W B).mp f
  let y := lineOf b (F.primitive b hb) r
  have cy : F.family.current y := ⟨b,hb,r,rfl⟩
  rw [e] at read
  have upper := read.bound
  simp only [List.length_append] at upper
  have l := inside (P:=[]) (Q:=U++Q) left cy
    (by simpa only [List.nil_append,List.append_assoc] using read)
  have rgt := inside (P:=P++U) (Q:=[]) right cy
    (by simpa only [List.append_nil] using read)
  simp only [List.length_append,List.length_nil,Nat.zero_add] at l rgt
  change 2*W.length ≤ (d+22)*y.p
  by_cases away : P.length+U.length ≤ A.length ∨ A.length+W.length ≤ P.length
  · rw [Nat.add_mul];omega
  by_cases eq : y = x
  · change Reads _ y _ _ at read
    rw [eq] at read ⊢
    have := run.contains read (by omega) (by omega)
    omega
  let s := max A.length P.length
  let t := min (A.length+W.length) (P.length+U.length)
  have both : Match y x s (t-s) :=
    read.common run.toReads (le_max_left ..) (le_max_right ..) (min_le_left ..) (min_le_right ..)
  have a := (Geometry.overlap cy cx eq both).1
  have b := (Geometry.overlap cx cy (Ne.symm eq) both.symm).1
  unfold s t at a b
  rw [Nat.add_mul]
  omega

theorem fit_occ (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (left : Fits (roots D n) d P) (right : Fits (roots D n) d Q)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (rt : Selection.Root T k a) (fr : FracPower a U)
    (large : 11*a.length ≤ U.length) (bound : 2*U.length ≤ (d+22)*a.length) :
    Fits (roots D n) (d+22) (P++U++Q) := by
  obtain ⟨z,cz,per,run⟩ := run_of_maxOcc (nextRoots_ctx T D hn sel) occ
    ((at_root sel hn).mpr rt) fr
  rw [← nextRoots_eq T D hn sel] at left right ⊢
  exact fit_run left right cz run (by rwa [per]) (by rwa [per])

/-- Type 2 of the preparation. The returned maximal extension has
measure strictly below 93. An unaltered shoulder can gain at most
10 periods of a triangle side and a further 11 from that extension. -/
theorem ready (sel : D.Rel = Selection.nextRel T k)
    (h : Ready T D P U Q a S) (turn : Corresponds T D P Q S X G Y)
    (left : Fits (roots D n) (n+d) P) (right : Fits (roots D n) (n+d) Q)
    (long : n*a.length ≤ U.length+72*a.length) (budget : 144 ≤ n) :
    Strip T D (d+42) (X++G++Y) ∧ G.length < 93*a.length ∧
      FullTurn T D 0 (P++U++Q) (X++G++Y) ∧
      (setData T D).toTower.cls (k+1) (X++G++Y) =
        (setData T D).toTower.cls (k+1) (P++U++Q) := by
  have bound := congrArg List.length h.eq
  rw [List.length_append,length_flatten_replicate] at bound
  obtain ⟨_,hi,big,fr⟩ := h.cost sel turn
  have short : G.length < 93*a.length := by omega
  have move : FullTurn T D 0 (P++U++Q) (X++G++Y) := by
    refine ⟨P,U,Q,a,S,rfl,h.root,h.maximal,h.eq,?_,turn.result⟩
    have hp := Nat.mul_le_mul_right a.length budget
    rw [Nat.sub_zero]
    omega
  refine ⟨⟨?_,?_⟩,short,move,insert_class sel (forget move)⟩
  · rw [← turn.result]; exact T.toTower.can_mem _ le_rfl _
  · rw [← nextRoots_eq T D h.pos sel] at left right
    obtain ⟨l,r⟩ := h.flanks sel turn left right
    rw [nextRoots_eq T D h.pos sel] at l r
    rw [show n+(d+42) = n+d+20+22 by omega]
    apply fit_occ h.pos sel l r turn.1 (h.root.inverse le_rfl) fr
    · rwa [FreeGroup.invRev_length]
    rw [FreeGroup.invRev_length]
    have := Nat.mul_le_mul_right a.length (show 186 ≤ n+d+20+22 by omega)
    omega


/-- Erasing whole periods at the start preserves both blockers.
The lemma also works for a remainder shorter than one full period. -/
theorem erase_run (run : Run (P++(L++V)++Q) x P.length (P.length+(L++V).length))
    (size : L.length = d*x.p) : Run (P++V++Q) x P.length (P.length+V.length) := by
  have shifted (j : ℕ) (lo : P.length ≤ j) :
      (P++V++Q)[j]? = (P++(L++V)++Q)[j+d*x.p]? := by
    simp only [List.append_assoc]
    rw [List.getElem?_append_right lo,List.getElem?_append_right (l₁:=P) (by omega),
      List.getElem?_append_right (l₁:=L) (by omega),show j+d*x.p-P.length-L.length = j-P.length by omega]
  refine ⟨⟨by omega,by simp,?_⟩,?_,?_⟩
  · intro j lo hi
    rw [shifted _ lo,run.at_pos _ (by omega) (by rw [List.length_append];omega),
      periodic_add_mul x.periodic]
  · intro j e
    have old := run.left j e
    simp only [List.append_assoc,List.getElem?_append_left (show j < P.length by omega)] at old ⊢
    exact old
  · rw [shifted _ (by omega)]
    have same := run.right
    rw [List.length_append,size,show P.length+(d*x.p+V.length) = P.length+V.length+d*x.p by omega,
      periodic_add_mul x.periodic] at same
    exact same

/-- A literal type 1 step when at least ten periods remain. -/
theorem erase_old (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++((List.replicate n a).flatten++V)++Q ∈ T.Can k)
    (tenV : (List.replicate 10 a).flatten <+: V) :
    P++V++Q ∈ T.Can k ∧
    T.can k (P++invRev (List.replicate n a).flatten++
      ((List.replicate n a).flatten++V)++Q) = P++V++Q ∧
    (setData T D).toTower.cls (k+1) (P++V++Q) =
      (setData T D).toTower.cls (k+1) (P++((List.replicate n a).flatten++V)++Q) := by
  have root : (List.replicate n a).flatten ∈ (setData T D).Rel (k+1) :=
    (at_root sel hn).mpr rt
  rw [← setData_Can_of_le T D le_rfl] at can
  have old := ((setData T D).lemma_4_25_type1 (i:=k) (by simp) (selected_ih3 T D hn sel)
    root can tenV).1
  rw [setData_Can_of_le T D le_rfl] at old
  refine ⟨old,?_,?_⟩
  · refine Eq.trans ?_ (T.ih6 k le_rfl _ old)
    apply (T.toTower.cls_eq_iff le_rfl).mp
    simp only [Tower.cls_append,Tower.cls_invRev]
    group
  · have e : (setData T D).toTower.cls (k+1) (List.replicate n a).flatten = 1 :=
      ((setData T D).toTower.cls_eq_one_iff _ _).mpr
        (Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨k+1,le_rfl,root⟩))
    simp only [Tower.cls_append,e,one_mul]

/-- Type 1 with an overlap-safe remainder. At the product budget
d=44 this gives strip 65, with no second turn. -/
theorem erase (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++((List.replicate n a).flatten++V)++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P
      ((List.replicate n a).flatten++V) Q)
    (pre : V <+: (List.replicate i a).flatten)
    (large : 11*a.length ≤ V.length) (small : V.length ≤ 75*a.length)
    (left : Fits (roots D n) (n+d) P) (right : Fits (roots D n) (n+d) Q) :
    Strip T D (d+22) (P++V++Q) ∧
    ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P V Q ∧
    T.can k (P++invRev (List.replicate n a).flatten++
      ((List.replicate n a).flatten++V)++Q) = P++V++Q ∧
    (setData T D).toTower.cls (k+1) (P++V++Q) =
      (setData T D).toTower.cls (k+1) (P++((List.replicate n a).flatten++V)++Q) := by
  have hn' : 1 ≤ n := by omega
  have tenV := S44b.prefix_pow_comparable (List.prefix_refl (List.replicate 10 a).flatten)
    pre (by rw [length_flatten_replicate];omega)
  obtain ⟨old,act,cls⟩ := erase_old hn' sel rt can tenV
  have frac : FracPower a ((List.replicate n a).flatten++V) := by
    obtain ⟨Z,e⟩ := pre
    exact ⟨n+i,(show _ <+: _ from ⟨Z,by rw [flatten_replicate_add,List.append_assoc,e]⟩).isInfix⟩
  have rootsEq := nextRoots_ctx T D hn' sel
  obtain ⟨x,cx,per,run⟩ := run_of_maxOcc rootsEq occ ((at_root sel hn').mpr rt) frac
  have short := erase_run (d:=n) run (by rw [length_flatten_replicate,per])
  refine ⟨⟨old,?_⟩,maxOcc_of_run rootsEq cx short (by omega),act,cls⟩
  rw [← nextRoots_eq T D hn' sel] at left right ⊢
  rw [← Nat.add_assoc]
  apply fit_run left right cx short (by omega)
  rw [per]
  have := Nat.mul_le_mul_right a.length (show 150 ≤ n+d+22 by omega)
  omega

end Burnside253.Paths.WindowTurn
end

-- Burnside253/WindowTurnLiteral
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Rigidity of the old tail in types 3 and 4. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a P U Q K Y V : Wd m}

/-- A nonfree suffix retained by the new representative forces the
turn to be literal. The suffix even fits inside the literal remainder. -/
theorem literal (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (large : 10*a.length ≤ U.length) (hv : TurnCompl n a U V)
    (res : T.can k (P++V++Q) = K++Y++Q) (tail : Y <:+ U)
    (bad : ¬ Sec72.Free (roots D n) 10 Y) :
    ∃ R, U = (List.replicate n a).flatten ++ R ∧ K++Y = P++R ∧ Y <:+ R := by
  rw [← nextRoots_eq T D hn sel] at bad
  unfold Sec72.Free at bad
  push Not at bad
  obtain ⟨b,hb,C,E,e⟩ := bad
  change Selection.Root T k b at hb
  have bigpre : (List.replicate n a).flatten ++ U <+: (List.replicate (n+i) a).flatten := by
    obtain ⟨Z,ez⟩ := pre
    exact ⟨Z,by rw [flatten_replicate_add,List.append_assoc,ez]⟩
  obtain ⟨H,shift⟩ := S44b.prefix_pow_comparable pre bigpre (by simp)
  have canH : P++U++H++Q ∈ T.Can k := by
    obtain ⟨Z,ez⟩ := S44b.prefix_pow_comparable (List.prefix_refl (List.replicate 10 a).flatten)
      pre (by rw [length_flatten_replicate];omega)
    have old : P++(List.replicate 10 a).flatten++(Z++Q) ∈ T.Can k := by
      simpa only [← ez,List.append_assoc] using can
    have extra := T.ih11 k le_rfl a P (Z++Q) P (Z++Q) rt.prim rt.red rt.fresh old old
      (n+10) (by omega)
    rw [List.append_assoc P U,shift,← ez]
    simpa only [flatten_replicate_add,List.append_assoc] using extra
  have newH : K++Y++H++Q ∈ T.Can k := by
    obtain ⟨J,ej⟩ := tail
    have nc := T.toTower.can_mem k le_rfl (P++V++Q)
    rw [res,← e] at nc
    rw [← ej,← e] at canH
    have extra := T.ih11 k le_rfl b (K++C) (E++Q) (P++J++C) (E++H++Q)
      hb.prim hb.red hb.fresh (by simpa only [List.append_assoc] using nc)
      (by simpa only [List.append_assoc] using canH) 10 le_rfl
    rw [← e]
    simpa only [List.append_assoc] using extra
  have eq : K++Y++H = P++U := by
    rw [T.can_turn_eq le_rfl hv,← S41.invRev_pow] at res
    have cl := congrArg (T.toTower.cls k) res
    rw [T.toTower.cls_can le_rfl,Tower.cls_append,Tower.cls_append _ _ (K++Y) Q] at cl
    have part := mul_right_cancel cl
    have same : T.can k (K++Y++H++Q) = T.can k (P++U++Q) := by
      apply (T.toTower.cls_eq_iff le_rfl).mp
      rw [Tower.cls_append,Tower.cls_append _ _ (K++Y),← part,
        Tower.cls_append _ _ (_++invRev _) U, mul_assoc _ _ (T.toTower.cls k H),
        ← Tower.cls_append,shift]
      simp only [Tower.cls_append,Tower.cls_invRev]
      group
    rw [T.ih6 k le_rfl _ newH,T.ih6 k le_rfl _ can] at same
    exact List.append_cancel_right same
  have whole : Y++H <:+ U := by
    have y : Y++H <:+ U++H := by
      obtain ⟨J,ej⟩ := tail
      exact ⟨J,by rw [← List.append_assoc,ej]⟩
    have u : U <:+ U++H := ⟨_,shift.symm⟩
    rcases le_total (Y++H).length U.length with l|l
    · exact List.suffix_of_suffix_length_le y u l
    obtain ⟨J,ej⟩ := List.suffix_of_suffix_length_le u y l
    have f : FracPower a (J++U++[]) := by
      rw [List.append_nil,ej]
      exact ⟨n+i, y.isInfix.trans (shift ▸ bigpre.isInfix)⟩
    have lft : P = K++J := by
      rw [List.append_assoc,← ej,← List.append_assoc] at eq
      exact (List.append_cancel_right eq).symm
    have := (occ.2 J [] K Q lft (by simp) ⟨a,(at_root sel hn).mpr rt,f⟩).1
    rw [← ej,this,List.nil_append]
  obtain ⟨J,ej⟩ := whole
  rw [← List.append_assoc] at ej
  refine ⟨J++Y,?_,?_,List.suffix_append _ _⟩
  · rw [← ej] at shift
    rw [← List.append_assoc] at shift
    exact ej.symm.trans (List.append_cancel_right shift)
  · rw [← ej,← List.append_assoc P] at eq
    exact List.append_cancel_right eq


theorem tail_split {Z : Wd m} (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (large : 10*a.length ≤ U.length) (hv : TurnCompl n a U V)
    (res : T.can k (P++V++Q) = K++Z) (tail : TurnTail n 10 a U Q Z) :
    (∃ Y R, Z = Y++R ∧ R <:+ Q ∧ Fits (roots D n) 20 Y) ∨
    (∃ R, U = (List.replicate n a).flatten ++ R ∧ K++Z = P++R++Q) := by
  obtain ⟨s,hs,_,hz⟩ := tail
  rcases le_total Z.length Q.length with l|l
  · refine .inl ⟨[],Z,by simp,List.suffix_of_suffix_length_le hz (List.suffix_append _ _) l,?_⟩
    intro b hb M sub fr
    have := sub.length_le
    simp at this
    simp [this]
  obtain ⟨Y,rfl⟩ := List.suffix_of_suffix_length_le (List.suffix_append s Q) hz l
  have sy : Y <:+ U := by
    obtain ⟨J,ej⟩ := hz
    rw [← List.append_assoc] at ej
    exact (show Y <:+ s from ⟨J,List.append_cancel_right ej⟩).trans hs
  by_cases bad : Sec72.Free (roots D n) 10 Y
  · refine .inl ⟨Y,Q,rfl,List.suffix_refl _,?_⟩
    rw [← nextRoots_eq T D hn sel] at bad ⊢
    intro b hb M sub fr
    have := Sec72.Free.bnd (nextRoots T hn).rotate hb bad M sub fr
    omega
  rw [← List.append_assoc] at res ⊢
  obtain ⟨R,eq,he,_⟩ := literal hn sel rt can occ pre large hv res sy bad
  exact .inr ⟨R,eq,by rw [he]⟩

end Burnside253.Paths.WindowTurn
end

-- Burnside253/WindowTurnForms
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The four shapes of a turn, with bounds for the short-remaining case. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a P U Q V X Y L G R S : Wd m}
    {d₁ d₂ d₃ e₁ e₂ e₃ : Wd m}

/-- The surviving left shoulder can retreat by at most one triangle
side whenever the renewed middle admits more than 21 periods. -/
def Renew (D : RankData m) (n : ℕ) (P Q X : Wd m) : Prop :=
  ∃ L G R, X = L++G++R ∧ L <+: P ∧ R <:+ Q ∧ Fits (roots D n) 62 G ∧
    (Fits (roots D n) 42 G ∨ ∃ Z A B, P = L++Z ∧ Fits (roots D n) 20 Z ∧
      G = A++B ∧ Fits (roots D n) 20 A ∧ Fits (roots D n) 42 B)

theorem side_fit (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hz : ((setData T D).toTower.ctxS (k+1) 10).Side X) :
    Fits (roots D n) 20 X := by
  rw [← rt_eq T D]
  intro b hb W sub fr
  have small := (selected_axioms hn sel).runs hz hb fr sub
  change W.length < 10*b.length at small
  omega

theorem remainder (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (pre : U <+: (List.replicate i a).flatten)
    (small : U.length ≤ n*a.length + 11*a.length)
    (eq : U = (List.replicate n a).flatten ++ V) :
    Fits (roots D n) 22 V := by
  rw [← nextRoots_eq T D hn sel]
  apply fragment_fit (by decide) (show a ∈ (nextRoots T hn).set from rt)
  · exact ⟨i,(show V <:+ U from ⟨_,eq.symm⟩).isInfix.trans pre.isInfix⟩
  rw [eq,List.length_append,length_flatten_replicate] at small
  omega

theorem renew_tail (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (large : 10*a.length ≤ U.length) (hv : TurnCompl n a U V)
    (small : U.length ≤ n*a.length + 11*a.length)
    (res : T.can k (P++V++Q) = L++G++Y) (tail : TurnTail n 10 a U Q Y)
    (left : L <+: P) (fit : Fits (roots D n) 40 G)
    (retreat : Fits (roots D n) 20 G ∨ ∃ Z A B, P = L++Z ∧ Fits (roots D n) 20 Z ∧
      G = A++B ∧ Fits (roots D n) 20 A ∧ Fits (roots D n) 20 B) :
    Renew D n P Q (T.can k (P++V++Q)) := by
  rcases tail_split hn sel rt can occ pre large hv res tail with ⟨W,R,e,s,f⟩|⟨W,e,h⟩
  · refine ⟨L,G++W,R,by rw [res,e];simp only [List.append_assoc],left,s,
      (fit.append f).mono (by decide),?_⟩
    rcases retreat with h|⟨Z,A,B,ez,z,eg,a,b⟩
    · exact .inl ((h.append f).mono (by decide))
    · exact .inr ⟨Z,A,B++W,ez,z,by rw [eg,List.append_assoc],a,(b.append f).mono (by decide)⟩
  · have b := remainder hn sel rt pre small e
    exact ⟨P,W,Q,res.trans h,List.prefix_refl _,List.suffix_refl _,b.mono (by decide),
      .inl (b.mono (by decide))⟩

/-- Even if the original occurrence leaves less than 31 periods for
the complement, its maximal extension is controlled whenever eleven
periods survive in the cut itself. -/
theorem surviving (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (long : n*a.length ≤ U.length+72*a.length)
    (left : Fits (roots D n) (n+44) P) (right : Fits (roots D n) (n+44) Q)
    (eq : U++S = (List.replicate n a).flatten)
    (cut : ((setData T D).toTower.ctxS (k+1) 10).Type2 P Q (invRev S) L d₁ d₂ d₃ G e₁ e₂ e₃ R)
    (len : 11*a.length ≤ G.length) : Strip T D 86 (T.can k (P++invRev S++Q)) := by
  have pos : 1 ≤ n := by omega
  have ha := (at_root sel pos).mpr rt
  have ax := selected_axioms pos sel
  have hc : ((setData T D).toTower.ctxS (k+1) 10).IsCompl a U (invRev S) :=
    ⟨S,eq,(TowerGlue.winv_linv _).symm⟩
  have size := congrArg List.length eq
  rw [List.length_append,length_flatten_replicate] at size
  have size' := congrArg List.length cut.hv
  rw [FreeGroup.invRev_length,List.length_append,List.length_append] at size'
  have base : d₂++G++(e₁++invRev U) = (List.replicate n (invRev a)).flatten := by
    rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,cut.hv,List.append_assoc _ e₁]
  have fv : FracPower (invRev a) G := ⟨n,d₂,_,base⟩
  obtain ⟨X,A,B,Y,hp,hq,hm⟩ := extend_occ ((setData T D).toTower.ctxS (k+1) 10)
    (L++d₃) G (e₃++R) ⟨_,(at_root sel pos).mpr (rt.inverse le_rfl),fv⟩
  obtain ⟨b,hb,fr⟩ := hm.1
  obtain ⟨N,pref,suff,fg,_⟩ := align pos (rt.inverse le_rfl)
    ((at_root sel pos).mp hb) base (by rw [FreeGroup.invRev_length];omega) fr
  have l : 10*a.length ≤ U.length := by have := Nat.mul_le_mul_right a.length hn; omega
  have u : U.length < n*a.length := by have := rt.prim.length_pos;omega
  rw [← TowerGlue.winv_linv a] at pref suff
  rw [← TowerGlue.winv_linv U] at suff
  rw [← setData_Can_of_le T D le_rfl] at can
  have la := ax.cost_left ha can occ hc l u cut ⟨X,hp.symm⟩ pref
  have lb := ax.cost_right ha can occ hc l u cut ⟨Y,hq.symm⟩ suff
  change A.length < 10*a.length at la
  change B.length < 10*a.length at lb
  have result : Corresponds T D P Q S X (A++G++B) Y :=
    ⟨hm,L,d₁,d₂,d₃,G,e₁,e₂,e₃,R,A,B,cut,hp,hq,rfl⟩
  refine ⟨T.toTower.can_mem k le_rfl _,?_⟩
  rw [result.result,show n+86=n+44+20+22 by omega]
  have fl := left.infix (show L <:+: P from ⟨[],d₁,by simp [cut.hL]⟩)
  have fr := right.infix (show R <:+: Q from ⟨e₂,[],by simp [cut.hR]⟩)
  have ld := side_fit pos sel ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
  have re := side_fit pos sel ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
  apply fit_occ pos sel ((fl.append ld).infix ⟨[],A,by rw [List.nil_append,hp]⟩)
    ((re.append fr).infix ⟨B,[],by rw [List.append_nil,hq]⟩ |>.mono (by omega))
    hm (rt.inverse le_rfl) fg
  · rw [FreeGroup.invRev_length,List.length_append,List.length_append];omega
  rw [FreeGroup.invRev_length,List.length_append,List.length_append]
  have := Nat.mul_le_mul_right a.length (show 186 ≤ n+44+20+22 by omega)
  omega


theorem forms (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (left : Fits (roots D n) (n+44) P) (right : Fits (roots D n) (n+44) Q)
    (small : U.length ≤ n*a.length + 11*a.length)
    (hv : TurnCompl n a U V) :
    Strip T D 86 (T.can k (P++V++Q)) ∨ Renew D n P Q (T.can k (P++V++Q)) := by
  have pos : 1 ≤ n := by omega
  have h3 := selected_ih3 T D pos sel
  have ha := (at_root sel pos).mpr rt
  have old : P++U++Q ∈ (setData T D).Can k := by
    rw [setData_Can_of_le T D le_rfl];exact can
  have large : 10*a.length ≤ U.length := by have := Nat.mul_le_mul_right a.length hn;omega
  have cuts := (setData T D).lemma_4_25_i_gen (i:=k) (by simp) h3
    ((setData T D).toTower.sideFree_zero k h3) (by omega) ha old
    (fun L c h f => by
      have := (occ.2 [c] [] L Q h (by simp) ⟨a,ha,by simpa using f⟩).1
      contradiction)
    (fun R c h f => by
      have := (occ.2 [] [c] P R (by simp) h ⟨a,ha,by simpa using f⟩).2
      contradiction) pre large hv
  rcases cuts with ⟨L,D₁,D₂,D₃,W,E₁,E₂,E₃,R,h⟩|⟨L,D₁,H,E₃,Z,h⟩|⟨L,E₃,Z,h⟩
  · have cut : ((setData T D).toTower.ctxS (k+1) 10).Type2 P Q V L D₁ D₂ D₃ W E₁ E₂ E₃ R :=
      ⟨h.hL,h.hR,h.hv,h.hres,h.hne,h.triD,h.triE⟩
    have sub : W <:+: V := ⟨D₂,E₁,h.hv.symm⟩
    have short : Fits (roots D n) 22 W ∨ Strip T D 86 (T.can k (P++V++Q)) := by
      rcases hv with eq|eq
      · let S := invRev V
        have e : V = invRev S := FreeGroup.invRev_invRev.symm
        rcases le_total (11*a.length) W.length with len|len
        · right
          rw [e] at cut ⊢
          exact surviving hn sel rt can occ long left right eq cut len
        left
        have pref : V <+: (List.replicate n (invRev a)).flatten :=
          ⟨invRev U,by rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,FreeGroup.invRev_invRev]⟩
        rw [← nextRoots_eq T D pos sel]
        apply fragment_fit (by decide) (show invRev a ∈ (nextRoots T pos).set from rt.inverse le_rfl)
          (show FracPower (invRev a) W from ⟨n,sub.trans pref.isInfix⟩)
        rw [FreeGroup.invRev_length];omega
      · exact .inl ((remainder pos sel rt pre small eq).infix sub)
    rcases short with short|done
    swap
    · exact .inl done
    have d := side_fit pos sel ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
    have e := side_fit pos sel ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
    have res := h.hres
    change (setData T D).can k _ = _ at res
    rw [setData_can_of_le T D le_rfl] at res
    exact .inr ⟨L,D₃++W++E₃,R,by rw [res]; simp only [List.append_assoc],
      ⟨_,h.hL.symm⟩,⟨_,h.hR.symm⟩,(d.append short).append e,
      .inr ⟨D₁,D₃,W++E₃,h.hL,side_fit pos sel ⟨_,_,_,cut.triD,.inl rfl⟩,
        List.append_assoc _ _ _,d,short.append e⟩⟩
  · obtain ⟨D₂,D₃,t,td,eq⟩ := h.triD
    obtain ⟨E₁,E₂,te⟩ := h.triE
    have d := side_fit pos sel ⟨_,_,_,td,.inr (.inr rfl)⟩
    have e := side_fit pos sel ⟨_,_,_,te,.inr (.inr rfl)⟩
    have s := d.infix (show H <:+: D₃ from ⟨[],t,by simp [eq]⟩)
    have res := h.hres
    change (setData T D).can k _ = _ at res
    rw [setData_can_of_le T D le_rfl,List.append_assoc L H E₃] at res
    exact .inr (renew_tail pos sel rt can occ pre large hv small res h.tail ⟨_,h.hL.symm⟩
      (s.append e) (.inr ⟨D₁,H,E₃,h.hL,side_fit pos sel ⟨_,_,_,td,.inl rfl⟩,rfl,s,e⟩))
  · obtain ⟨E₁,E₂,te⟩ := h.triE
    have e := side_fit pos sel ⟨_,_,_,te,.inr (.inr rfl)⟩
    have res := h.hres
    change (setData T D).can k _ = _ at res
    rw [setData_can_of_le T D le_rfl] at res
    exact .inr (renew_tail pos sel rt can occ pre large hv small res h.tail h.hL
      (e.mono (by decide)) (.inl e))

end Burnside253.Paths.WindowTurn
end

-- Burnside253/WindowTurnPrepare
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Preparation of a single exceptionally long maximal reading. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a P U Q V X Y L G R S : Wd m}

theorem complement (n : ℕ) (pre : U <+: (List.replicate i a).flatten) :
    ∃ V, TurnCompl n a U V := by
  rcases le_total U.length (List.replicate n a).flatten.length with l|l
  · obtain ⟨S,e⟩ := S44b.prefix_pow_comparable pre (List.prefix_refl _) l
    exact ⟨invRev S,.inl (by rw [FreeGroup.invRev_invRev,e])⟩
  obtain ⟨V,e⟩ := S44b.prefix_pow_comparable (List.prefix_refl _) pre l
  exact ⟨V,.inr e.symm⟩

theorem turn_class (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (hv : TurnCompl n a U V) :
    (setData T D).toTower.cls (k+1) (T.can k (P++V++Q)) =
      (setData T D).toTower.cls (k+1) (P++U++Q) := by
  let Z := (setData T D).toTower
  have old (W : Wd m) : Z.cls (k+1) (T.can k W) = Z.cls (k+1) W :=
    Eq.symm (QuotientGroup.eq.mpr (old_subgroup T D (T.toTower.can_equiv le_rfl _)))
  have e : Z.cls (k+1) (List.replicate n a).flatten = 1 := by
    apply (Z.cls_eq_one_iff _ _).mpr
    have h : (List.replicate n a).flatten ∈ Z.Rel (k+1) := by
      rw [show Z.Rel (k+1) = Selection.nextRel T k from (setData_rel_succ T D).trans sel]
      exact ⟨a,rt,rfl⟩
    exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨k+1,le_rfl,h⟩)
  rw [T.can_turn_eq le_rfl hv,← S41.invRev_pow,old]
  simp only [Tower.cls_append,Tower.cls_invRev,e,inv_one,mul_one]
  rfl

/-- Full dichotomy. The short middle can only be necessary when less
than 31 periods remain before the defining power. -/
theorem prepare_of_compl (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (upper : U.length ≤ n*a.length+75*a.length)
    (left : Fits (roots D n) (n+44) P) (right : Fits (roots D n) (n+44) Q)
    (hv : TurnCompl n a U V) :
    Strip T D 86 (T.can k (P++V++Q)) ∨
    (n*a.length+2 < U.length+31*a.length ∧ U.length < n*a.length+11*a.length ∧
      Renew D n P Q (T.can k (P++V++Q))) := by
  have hp := rt.prim.length_pos
  have large : 11*a.length ≤ U.length := by have := Nat.mul_le_mul_right a.length hn;omega
  rcases le_or_gt (U.length+31*a.length) (n*a.length+2) with room|room
  · left
    rcases hv with eq|eq
    · have h : Ready T D P U Q a (invRev V) := ⟨can,rt,occ,eq,by omega,room⟩
      obtain ⟨X,G,Y,turn⟩ := h.exists_corresponding sel
      have res := turn.result
      rw [FreeGroup.invRev_invRev] at res
      rw [res]
      exact (ready sel h turn left right long (by omega)).1
    · rw [eq,List.length_append,length_flatten_replicate] at room
      omega
  rcases lt_or_ge U.length (n*a.length + 11*a.length) with small|big
  · exact (forms hn sel rt can occ pre long left right small.le hv).imp_right
      fun r => ⟨room,small,r⟩
  left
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
  obtain ⟨⟨old,fit⟩,_⟩ := erase hn sel rt can occ p (by omega) (by omega) left right
  rw [T.ih6 k le_rfl _ old]
  exact ⟨old,fit.mono (by omega)⟩

theorem prepare (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (upper : U.length ≤ n*a.length+75*a.length)
    (left : Fits (roots D n) (n+44) P) (right : Fits (roots D n) (n+44) Q) :
    ∃ V X, TurnCompl n a U V ∧ T.can k (P++V++Q) = X ∧ X ∈ T.Can k ∧
      (setData T D).toTower.cls (k+1) X = (setData T D).toTower.cls (k+1) (P++U++Q) ∧
      (Strip T D 86 X ∨ (n*a.length+2 < U.length+31*a.length ∧
        U.length < n*a.length+11*a.length ∧ Renew D n P Q X)) := by
  obtain ⟨V,hv⟩ := complement n pre
  exact ⟨V,_,hv,rfl,T.toTower.can_mem k le_rfl _,turn_class sel rt hv,
    prepare_of_compl hn sel rt can occ pre long upper left right hv⟩

end Burnside253.Paths.WindowTurn
end

-- Burnside253/Thin251Split
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Rigidity of the old tail in types 3 and 4. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a P U Q K Y V : Wd m}

theorem tail_split249 {Z : Wd m} (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (large : 10*a.length ≤ U.length) (hv : TurnCompl n a U V)
    (res : T.can k (P++V++Q) = K++Z) (tail : TurnTail n 10 a U Q Z) :
    (Z <:+ Q ∨ ∃ Y, Z = Y++Q ∧ Y <:+ U ∧ Fits (roots D n) 20 Y) ∨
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
  · refine .inl (.inr ⟨Y,rfl,sy,?_⟩)
    rw [← nextRoots_eq T D hn sel] at bad ⊢
    intro b hb M sub fr
    have := Sec72.Free.bnd (nextRoots T hn).rotate hb bad M sub fr
    omega
  rw [← List.append_assoc] at res ⊢
  obtain ⟨R,eq,he,_⟩ := literal hn sel rt can occ pre large hv res sy bad
  exact .inr ⟨R,eq,by rw [he]⟩

end Burnside253.Paths.WindowTurn
end

-- Burnside253/Thin251Deep
section
-- SPDX-License-Identifier: GPL-3.0-only







namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a b L P V Q R : Wd m}

theorem align_for_deep {d : ℕ} (hn : 1 ≤ n) (ha : Selection.Root T k a) (hb : Selection.Root T k b)
    (base : L++V++R = (List.replicate d a).flatten)
    (big : 2*a.length ≤ V.length) (len : a.length = b.length) (fr : FracPower b (P++V++Q)) :
    ∃ N, P <:+ (List.replicate N a).flatten ++ L ∧
      Q <+: R ++ (List.replicate N a).flatten ∧
      FracPower a (P++V++Q) ∧ a.length = b.length := by
  have dp : 0 < d := by
    have z := congrArg List.length base
    have pos := ha.prim.length_pos
    rw [List.length_append,List.length_append,length_flatten_replicate] at z
    by_contra! no
    rw [show d = 0 by omega,zero_mul] at z;omega
  obtain ⟨j,N,pre⟩ := S44b.frac_prefix_rot hb.prim.length_pos fr
  let c := b.rotate j
  have hc : Selection.Root T k c := hb.rotate hn le_rfl j
  have eq : V++R++(List.replicate N a).flatten++L =
      (List.replicate (d+N) (a.rotate L.length)).flatten := by
    rw [← L515.pow_rotate ha.prim.length_pos,flatten_replicate_add,← base]
    simp only [List.append_assoc]
    rw [List.rotate_append_length_eq]
    simp only [List.append_assoc]
  have pre' : P++V++Q <+: (List.replicate (d+N) c).flatten :=
    pre.trans (TowerFull.pow_prefix_le (by omega))
  obtain ⟨S,hs⟩ := pre'
  have eq' : V++Q++S++P = (List.replicate (d+N) (c.rotate P.length)).flatten := by
    rw [← L515.pow_rotate hc.prim.length_pos,← hs]
    simp only [List.append_assoc]
    rw [List.rotate_append_length_eq]
    simp only [List.append_assoc]
  have pa : V <+: (List.replicate (d+N) (a.rotate L.length)).flatten := by
    rw [← eq]; exact ⟨R++(List.replicate N a).flatten++L,by simp [List.append_assoc]⟩
  have pc : V <+: (List.replicate (d+N) (c.rotate P.length)).flatten := by
    rw [← eq']; exact ⟨Q++S++P, by simp [List.append_assoc]⟩
  have h₁ := ha.rotate hn le_rfl L.length
  have h₂ := hc.rotate hn le_rfl P.length
  have same : a.rotate L.length = c.rotate P.length := by
    by_contra ne
    have := (Selection.same_overlap h₁ h₂ ne (by simp [c,len]) pa pc).1
    simp only [c,List.length_rotate] at this; omega
  have len := congrArg List.length same
  simp only [c,List.length_rotate] at len
  rw [same,← eq'] at eq
  have small := pre.length_le
  simp only [List.length_append,length_flatten_replicate,List.length_rotate,← len] at small
  have fq : Q <+: R++(List.replicate N a).flatten := by
    have sub : Q <+: R++(List.replicate N a).flatten++L := by
      simp only [List.append_assoc] at eq
      exact ⟨S++P,by rw [List.append_assoc]; exact (List.append_cancel_left eq).symm⟩
    apply List.prefix_of_prefix_length_le sub (List.prefix_append _ L)
    rw [List.length_append,length_flatten_replicate]; omega
  have fp : P <:+ (List.replicate (d+N) a).flatten++L := by
    rw [flatten_replicate_add,← base]
    exact ⟨L++(V++Q++S), by rw [List.append_assoc L,← eq];simp [List.append_assoc]⟩
  have fq' : Q <+: R++(List.replicate (d+N) a).flatten :=
    fq.trans ⟨(List.replicate d a).flatten,by rw [Nat.add_comm d N,flatten_replicate_add,List.append_assoc]⟩
  refine ⟨d+N,fp,fq',?_,len⟩
  obtain ⟨X,hX⟩ := fp
  obtain ⟨Y,hY⟩ := fq'
  refine ⟨(d+N)+d+(d+N),X,Y,?_⟩
  rw [flatten_replicate_add,flatten_replicate_add (d+N) d,← base]
  have e := congrArg₂ (fun u v : Wd m => u++V++v) hX hY
  simpa only [List.append_assoc] using e


end Burnside253.Paths
end

-- Burnside253/FastAlign
section
-- SPDX-License-Identifier: GPL-3.0-only







namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a b L P V Q R : Wd m}

theorem align_one {d : ℕ} (hn : 1 ≤ n) (ha : Selection.Root T k a) (hb : Selection.Root T k b)
    (base : L++V++R = (List.replicate d a).flatten)
    (big : a.length ≤ V.length) (len : a.length = b.length) (fr : FracPower b (P++V++Q)) :
    ∃ N, P <:+ (List.replicate N a).flatten ++ L ∧
      Q <+: R ++ (List.replicate N a).flatten ∧
      FracPower a (P++V++Q) ∧ a.length = b.length := by
  have dp : 0 < d := by
    have z := congrArg List.length base
    have pos := ha.prim.length_pos
    rw [List.length_append,List.length_append,length_flatten_replicate] at z
    by_contra! no
    rw [show d = 0 by omega,zero_mul] at z;omega
  obtain ⟨j,N,pre⟩ := S44b.frac_prefix_rot hb.prim.length_pos fr
  let c := b.rotate j
  have hc : Selection.Root T k c := hb.rotate hn le_rfl j
  have eq : V++R++(List.replicate N a).flatten++L =
      (List.replicate (d+N) (a.rotate L.length)).flatten := by
    rw [← L515.pow_rotate ha.prim.length_pos,flatten_replicate_add,← base]
    simp only [List.append_assoc]
    rw [List.rotate_append_length_eq]
    simp only [List.append_assoc]
  have pre' : P++V++Q <+: (List.replicate (d+N) c).flatten :=
    pre.trans (TowerFull.pow_prefix_le (by omega))
  obtain ⟨S,hs⟩ := pre'
  have eq' : V++Q++S++P = (List.replicate (d+N) (c.rotate P.length)).flatten := by
    rw [← L515.pow_rotate hc.prim.length_pos,← hs]
    simp only [List.append_assoc]
    rw [List.rotate_append_length_eq]
    simp only [List.append_assoc]
  have pa : V <+: (List.replicate (d+N) (a.rotate L.length)).flatten := by
    rw [← eq]; exact ⟨R++(List.replicate N a).flatten++L,by simp [List.append_assoc]⟩
  have pc : V <+: (List.replicate (d+N) (c.rotate P.length)).flatten := by
    rw [← eq']; exact ⟨Q++S++P, by simp [List.append_assoc]⟩
  have h₁ := ha.rotate hn le_rfl L.length
  have h₂ := hc.rotate hn le_rfl P.length
  have same : a.rotate L.length = c.rotate P.length := by
    have e₁ : a.rotate L.length <+: V := by
      have su : a.rotate L.length <+: (List.replicate (d+N) (a.rotate L.length)).flatten := by
        rw [show d+N = (d+N-1)+1 by omega,List.replicate_succ,List.flatten_cons]
        exact List.prefix_append _ _
      exact List.prefix_of_prefix_length_le su pa (by rw [List.length_rotate];omega)
    have e₂ : c.rotate P.length <+: V := by
      have su : c.rotate P.length <+: (List.replicate (d+N) (c.rotate P.length)).flatten := by
        rw [show d+N = (d+N-1)+1 by omega,List.replicate_succ,List.flatten_cons]
        exact List.prefix_append _ _
      exact List.prefix_of_prefix_length_le su pc (by simp [c];omega)
    exact (List.prefix_of_prefix_length_le e₁ e₂ (by simp [c,len])).eq_of_length (by simp [c,len])
  have len := congrArg List.length same
  simp only [c,List.length_rotate] at len
  rw [same,← eq'] at eq
  have small := pre.length_le
  simp only [List.length_append,length_flatten_replicate,List.length_rotate,← len] at small
  have fq : Q <+: R++(List.replicate N a).flatten := by
    have sub : Q <+: R++(List.replicate N a).flatten++L := by
      simp only [List.append_assoc] at eq
      exact ⟨S++P,by rw [List.append_assoc]; exact (List.append_cancel_left eq).symm⟩
    apply List.prefix_of_prefix_length_le sub (List.prefix_append _ L)
    rw [List.length_append,length_flatten_replicate]; omega
  have fp : P <:+ (List.replicate (d+N) a).flatten++L := by
    rw [flatten_replicate_add,← base]
    exact ⟨L++(V++Q++S), by rw [List.append_assoc L,← eq];simp [List.append_assoc]⟩
  have fq' : Q <+: R++(List.replicate (d+N) a).flatten :=
    fq.trans ⟨(List.replicate d a).flatten,by rw [Nat.add_comm d N,flatten_replicate_add,List.append_assoc]⟩
  refine ⟨d+N,fp,fq',?_,len⟩
  obtain ⟨X,hX⟩ := fp
  obtain ⟨Y,hY⟩ := fq'
  refine ⟨(d+N)+d+(d+N),X,Y,?_⟩
  rw [flatten_replicate_add,flatten_replicate_add (d+N) d,← base]
  have e := congrArg₂ (fun u v : Wd m => u++V++v) hX hY
  simpa only [List.append_assoc] using e


namespace WindowTurn
open FreeGroup (invRev)
open Burnside253.Step (withRoots)

def OneGuard (F : Roots (Fin m × Bool)) (L W : Wd m) (q : ℕ) : Prop :=
  q < W.length → ∀ b ∈ F.set, b.length = q →
    ∀ X : Wd m, X <:+ L → FracPower b (X++W) → X.length < 10*q

theorem guard_one {L' d₁ d₂ d₃ e₁ e₂ e₃ R' U S : Wd m}
    (hn : 1 ≤ n) (rt : Selection.Root T k a) (can : L++U++R ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc L U R)
    (eq : U++S = (List.replicate n a).flatten)
    (l : 10*a.length ≤ U.length)
    (cut : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 L R (invRev S)
        L' d₁ d₂ d₃ V e₁ e₂ e₃ R') :
    OneGuard (nextRoots T hn) (L'++d₃) V a.length ∧
    OneGuard (nextRoots T hn) (invRev R'++invRev e₃) (invRev V) a.length := by
  have sel : (withRoots T).Rel = Selection.nextRel T k := rfl
  have ax := selected_axioms hn sel
  have ha := (at_root sel hn).mpr rt
  have hc : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).IsCompl a U (invRev S) :=
    ⟨S,eq,(TowerGlue.winv_linv _).symm⟩
  have old : L++U++R ∈ ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Can := by
    change L++U++R ∈ (setData T (withRoots T)).Can k
    rw [setData_Can_of_le T (withRoots T) le_rfl];exact can
  have base : d₂++V++(e₁++invRev U) = (List.replicate n (invRev a)).flatten := by
    rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,cut.hv,List.append_assoc _ e₁]
  have size := congrArg List.length base
  simp only [List.length_append,length_flatten_replicate,FreeGroup.invRev_length] at size
  constructor
  · intro long b hb per X sub fr
    have ff : FracPower b (X++V++[]) := by rwa [List.append_nil]
    obtain ⟨N,pref,_⟩ := align_one hn (rt.inverse le_rfl) hb base
      (by rw [FreeGroup.invRev_length];omega) (by rw [FreeGroup.invRev_length,per]) ff
    rw [← TowerGlue.winv_linv a] at pref
    exact ax.cost_left ha old occ hc l (by change U.length < n*a.length; omega) cut sub pref
  · intro long b hb per X sub fr
    rw [FreeGroup.invRev_length] at long
    have ff : FracPower (invRev b) ([]++V++invRev X) := by
      simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.nil_append] using
        fracPower_invRev fr
    obtain ⟨N,_,suff,_⟩ := align_one hn (rt.inverse le_rfl)
      ((show Selection.Root T k b from hb).inverse le_rfl) base
      (by rw [FreeGroup.invRev_length];omega)
      (by rw [FreeGroup.invRev_length,FreeGroup.invRev_length,per]) ff
    rw [← TowerGlue.winv_linv a,← TowerGlue.winv_linv U] at suff
    have sub' : invRev X <+: e₃++R' := by
      simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev] using prefix_invRev_of_suffix sub
    have bnd := ax.cost_right ha old occ hc l (by change U.length < n*a.length; omega) cut sub' suff
    rwa [FreeGroup.invRev_length] at bnd



end WindowTurn
end Burnside253.Paths
end

-- Burnside253/WindowTurnProduct
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Applying the turn to an inherited product window. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k i t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a P U Q V X Y L E R : Wd m}

/-- A reading which exceeds the budget on either shoulder together with
the middle must consume a nonempty part of both shoulders. -/
theorem crosses {S : Set (Wd m)} (fl : Fits S (n+44) L) (fe : Fits S t E)
    (fr : Fits S (n+44) R) (eq : L++E++R = P++U++Q)
    (root : a ∈ S) (f : FracPower a U)
    (large : (n+44+t)*a.length < 2*U.length) :
    P <+: L ∧ P.length < L.length ∧ Q <:+ R ∧ Q.length < R.length := by
  have size := congrArg List.length eq
  simp only [List.length_append] at size
  have p : P.length < L.length := by
    by_contra! late
    have sub : U++Q <:+ E++R :=
      List.suffix_of_suffix_length_le
        (show U++Q <:+ P++U++Q from ⟨P,by rw [List.append_assoc]⟩)
        (show E++R <:+ P++U++Q from ⟨L,by rw [← eq,List.append_assoc]⟩)
        (by simp only [List.length_append]; omega)
    have er : Fits S (n+44+t) (E++R) := (fe.append fr).mono (by omega)
    exact large.not_ge (er a root _ (List.infix_append_left.trans sub.isInfix) f)
  have q : Q.length < R.length := by
    by_contra! early
    have sub : P++U <+: L++E :=
      List.prefix_of_prefix_length_le (List.prefix_append _ Q)
        (show L++E <+: P++U++Q from ⟨R,eq⟩) (by simp only [List.length_append]; omega)
    exact large.not_ge ((fl.append fe) a root _ (List.infix_append_right.trans sub.isInfix) f)
  exact ⟨List.prefix_of_prefix_length_le
    (show P <+: P++U++Q from ⟨U++Q,by rw [List.append_assoc]⟩)
    (show L <+: P++U++Q from ⟨E++R,by rw [← eq,List.append_assoc]⟩) p.le,p,
    List.suffix_of_suffix_length_le (List.suffix_append _ _)
      (show R <:+ P++U++Q from ⟨L++E,eq⟩) q.le,q⟩

/-- Either the new representative is already in the chart or a fresh
window remains, with both inherited shoulders strictly shorter. -/
theorem product_step (hn : 232 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (can : L++E++R ∈ T.Can k) (fl : Fits (roots D n) (n+44) L)
    (fe : Fits (roots D n) t E) (fr : Fits (roots D n) (n+44) R)
    (ht : t ≤ 62) (room : 190+t ≤ n)
    (bad : ¬Fits (roots D n) (n+(n-144)) (L++E++R)) :
    ∃ P U Q a V X, L++E++R = P++U++Q ∧
      P <+: L ∧ P.length < L.length ∧ Q <:+ R ∧ Q.length < R.length ∧
      Selection.Root T k a ∧ ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q ∧
      (n-72)*a.length < U.length ∧ TurnCompl n a U V ∧ T.can k (P++V++Q) = X ∧
      X ∈ T.Can k ∧ (setData T D).toTower.cls (k+1) X =
        (setData T D).toTower.cls (k+1) (L++E++R) ∧
      (Strip T D 86 X ∨ (n*a.length+2 < U.length+31*a.length ∧
        U.length < n*a.length+11*a.length ∧ Renew D n P Q X)) := by
  have pos : 1 ≤ n := by omega
  rw [← nextRoots_eq T D pos sel] at bad
  unfold Fits at bad
  push Not at bad
  obtain ⟨b,hb,M,⟨H,K,eq⟩,fm,long⟩ := bad
  have len : 52*b.length ≤ M.length := by
    have := Nat.mul_le_mul_right b.length (show 106 ≤ n+(n-144) by omega)
    omega
  obtain ⟨u,hu,per,_,_,wide⟩ := Marks.cover hb fm eq.symm len
  obtain ⟨P,U,Q,c,e,_,_,width,hc,size,fu,hm,_⟩ := Marks.literal (nextRoots_ctx T D pos sel) hu
  have root := (at_root sel pos).mp hc
  have hc' : c ∈ roots D n := by rw [← rt_eq T D];exact hc
  have over : (n-72)*c.length < U.length := by
    rw [show n+(n-144) = 2*(n-72) by omega,Nat.mul_assoc] at long
    rw [size,per,width]
    omega
  have large : (n+44+t)*c.length < 2*U.length := by
    have h := Nat.mul_le_mul_right c.length (show n+44+t ≤ 2*(n-72) by omega)
    rw [Nat.mul_assoc] at h
    omega
  obtain ⟨pl,lp,qr,lq⟩ := crosses fl fe fr e hc' fu large
  have upper := ((fl.append fe).append fr) c hc' U ⟨P,Q,e.symm⟩ fu
  have bound : U.length ≤ n*c.length+75*c.length := by
    have b := Nat.mul_le_mul_right c.length (show n+44+t+(n+44) ≤ 2*n+150 by omega)
    rw [Nat.add_mul (2*n), Nat.mul_assoc] at b
    omega
  obtain ⟨j,N,pre⟩ := S44b.frac_prefix_rot root.prim.length_pos fu
  have rt := root.rotate pos le_rfl j
  have l : n*(c.rotate j).length ≤ U.length+72*(c.rotate j).length := by
    rw [List.length_rotate]
    rw [Nat.sub_mul] at over
    omega
  obtain ⟨V,X,hv,hx,old,cls,goal⟩ := prepare (by omega) sel rt (e ▸ can) hm pre l
    (by rw [List.length_rotate]; exact bound) (fl.infix pl.isInfix) (fr.infix qr.isInfix)
  exact ⟨P,U,Q,_,V,X,e,pl,lp,qr,lq,rt,hm,by rwa [List.length_rotate],
    hv,hx,old,by rw [e];exact cls,goal⟩

/-- At 252 and above the two-sided preparation iterates by induction
on the length of the left shoulder. No choice of canonical form of
the next rank, or finiteness of a window, is needed. -/
theorem iterate {L E R : Wd m} (hn : 252 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (can : L++E++R ∈ T.Can k) (fl : Fits (roots D n) (n+44) L)
    (fe : Fits (roots D n) 62 E) (fr : Fits (roots D n) (n+44) R) :
    ∃ Z, Strip T D (n-144) Z ∧ (setData T D).toTower.cls (k+1) Z =
      (setData T D).toTower.cls (k+1) (L++E++R) := by
  by_cases good : Fits (roots D n) (n+(n-144)) (L++E++R)
  · exact ⟨_,⟨can,good⟩,rfl⟩
  obtain ⟨P,U,Q,a,V,X,_,pl,lp,qr,_,_,_,_,_,_,old,cls,result⟩ :=
    product_step (by omega) sel can fl fe fr le_rfl (by omega) good
  rcases result with done|⟨_,_,A,B,C,e,pa,sc,fit,_⟩
  · exact ⟨X,⟨old,done.2.mono (by omega)⟩,cls⟩
  rw [e] at old cls
  obtain ⟨Z,hz,c⟩ := iterate hn sel old (fl.infix (pa.trans pl).isInfix)
    fit (fr.infix (sc.trans qr).isInfix)
  exact ⟨Z,hz,c.trans cls⟩
termination_by L.length
decreasing_by exact lt_of_le_of_lt pa.length_le lp

end Burnside253.Paths.WindowTurn
end

-- Burnside253/WindowTurnUnique
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! There is at most one renewed reading above the 86 strip. In
particular, this includes both one-sided cases in the preparation. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {F : Roots (Fin m × Bool)} {P Q X L R : Wd m}
    {u v : Marks.Mark (Fin m × Bool)}

/-- Cut the new middle after its first short side. -/
theorem Renew.cut (r : Renew D n P Q X) (fl : Fits (roots D n) (n+44) P)
    (fr : Fits (roots D n) (n+44) Q) :
    ∃ A B, X = A++B ∧ Fits (roots D n) (n+64) A ∧ Fits (roots D n) (n+86) B := by
  obtain ⟨L,G,R,e,p,q,_,t⟩ := r
  have l := fl.infix p.isInfix
  have y := fr.infix q.isInfix
  rcases t with short | ⟨Z,A,B,_,_,h,a,b⟩
  · exact ⟨L,G++R,by rw [e,List.append_assoc],l.mono (by omega),(short.append y).mono (by omega)⟩
  · exact ⟨L++A,B++R,by rw [e,h];simp only [List.append_assoc],
      (l.append a).mono (by omega),(b.append y).mono (by omega)⟩

theorem across_cut (left : Fits F.set (n+64) L) (right : Fits F.set (n+86) R)
    (h : Marks.Good F.family (L++R) u) (long : (n+86)*u.line.p < 2*u.width) :
    u.start < L.length ∧ L.length+11*u.line.p < u.stop := by
  have l := inside (P:=[]) (Q:=R) left h.current
    (by simpa only [List.nil_append] using h.run.toReads : Reads ([]++L++R) u.line u.start u.stop)
  have r := inside (P:=L) (Q:=[]) right h.current
    (by simpa only [List.append_nil] using h.run.toReads : Reads (L++R++[]) u.line u.start u.stop)
  have hi := h.run.bound
  rw [List.length_append] at hi
  simp only [List.length_nil,Nat.zero_add,Nat.add_mul] at l r
  unfold Marks.Mark.width at long
  rw [Nat.add_mul] at long
  omega

/-- The result holds for the strip 86, even when the inherited
window permits a larger bound. -/
theorem Renew.unique (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (r : Renew D n P Q X) (fl : Fits (roots D n) (n+44) P)
    (fr : Fits (roots D n) (n+44) Q)
    (hit : u ∈ Marks.all (nextRoots T hn).family X) (large : (n+86)*u.line.p < 2*u.width)
    (hit' : v ∈ Marks.all (nextRoots T hn).family X) (large' : (n+86)*v.line.p < 2*v.width) :
    u = v := by
  obtain ⟨A,B,e,l,y⟩ := r.cut fl fr
  rw [← nextRoots_eq T D hn sel] at l y
  rw [e] at hit hit'
  have hu := Marks.mem_iff.mp hit
  have hv := Marks.mem_iff.mp hit'
  obtain ⟨s,t⟩ := across_cut l y hu large
  obtain ⟨s',t'⟩ := across_cut l y hv large'
  rcases lt_trichotomy u.start v.start with lt|eq|gt
  · have := (hu.run.ordered_overlap hv.run hu.current hv.current lt ((hu.order hv).mp lt)).1
    omega
  · exact hu.start_inj hv eq
  · have := (hv.run.ordered_overlap hu.run hv.current hu.current gt ((hv.order hu).mp gt)).1
    omega

theorem Renew.exception (hn : 232 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (r : Renew D n P Q X) (fl : Fits (roots D n) (n+44) P)
    (fr : Fits (roots D n) (n+44) Q)
    (bad : ¬ Fits (roots D n) (n+(n-144)) X) :
    ∃! u, u ∈ Marks.all (nextRoots T (by omega)).family X ∧ (n-72)*u.line.p < u.width := by
  have one : 1 ≤ n := by omega
  rw [← nextRoots_eq T D one sel] at bad
  unfold Fits at bad
  push Not at bad
  obtain ⟨a,ha,U,⟨H,K,eq⟩,f,long⟩ := bad
  have small := Nat.mul_le_mul_right a.length (show 52 ≤ n-72 by omega)
  rw [show n+(n-144) = 2*(n-72) by omega,Nat.mul_assoc] at long
  obtain ⟨u,hit,per,_,_,cover⟩ := Marks.cover ha f eq.symm (show 52*a.length ≤ U.length by omega)
  have large : (n-72)*u.line.p < u.width := by rw [per];omega
  have over {w : Marks.Mark (Fin m × Bool)} (h : (n-72)*w.line.p < w.width) :
      (n+86)*w.line.p < 2*w.width := by
    have b := Nat.mul_le_mul_right w.line.p (show n+86 ≤ 2*(n-72) by omega)
    rw [Nat.mul_assoc] at b
    omega
  exact ⟨u,⟨hit,large⟩,fun _ v => r.unique one sel fl fr v.1 (over v.2) hit (over large)⟩

end Burnside253.Paths.WindowTurn
end

-- Burnside253/WindowTurnInput
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Product of two old canonical inputs in the 44 strip. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B X : Wd m}

theorem ih10_input (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (ha : Strip T D 44 A) (hb : Strip T D 44 B) :
    ∃ L E R, T.can k (A++B) = L++E++R ∧ L <+: A ∧ R <:+ B ∧
      Fits (roots D n) (n+44) L ∧ Fits (roots D n) 20 E ∧ Fits (roots D n) (n+44) R := by
  obtain ⟨P,I,J,K,Q,F,t,hA,hB,_,can⟩ := T.toTower.ih10_exists le_rfl ha.1 hb.1
  have l : P <+: A := ⟨I++F,by rw [hA,List.append_assoc]⟩
  have r : Q <:+ B := ⟨_,hB.symm⟩
  refine ⟨P,K,Q,can,l,r,ha.2.infix l.isInfix,?_,hb.2.infix r.isInfix⟩
  rw [← nextRoots_eq T D hn sel]
  have free : Sec72.Free (nextRoots T hn).set 10 K :=
    fun a h => t.2.2.1.2 a h.prim (fun j _ hj => h.fresh j hj)
  intro a h W sub fr
  have := Sec72.Free.bnd (nextRoots T hn).rotate h free W sub fr
  omega

/-- For n ≥ 232, after at most one turn every remaining violation of
the chart bound is concentrated in a unique actual list entry. -/
theorem ih10_step (hn : 232 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (ha : Strip T D 44 A) (hb : Strip T D 44 B) :
    ∃ X, X ∈ T.Can k ∧ (setData T D).toTower.cls (k+1) X =
      (setData T D).toTower.cls (k+1) (A++B) ∧
      (Strip T D (n-144) X ∨
        ∃ P Q, P <+: A ∧ Q <:+ B ∧ Renew D n P Q X ∧
          ∃! u, u ∈ Marks.all (nextRoots T (by omega)).family X ∧
            (n-72)*u.line.p < u.width) := by
  obtain ⟨L,E,R,e,l,r,fl,fe,fr⟩ := ih10_input (by omega) sel ha hb
  have old := T.toTower.can_mem k le_rfl (A++B)
  have cls : (setData T D).toTower.cls (k+1) (T.can k (A++B)) =
      (setData T D).toTower.cls (k+1) (A++B) :=
    Eq.symm (QuotientGroup.eq.mpr (old_subgroup T D (T.toTower.can_equiv le_rfl _)))
  rw [e] at old cls
  by_cases good : Fits (roots D n) (n+(n-144)) (L++E++R)
  · exact ⟨_,old,cls,.inl ⟨old,good⟩⟩
  obtain ⟨P,U,Q,a,V,X,_,pl,_,qr,_,_,_,_,_,_,can,c,h⟩ :=
    product_step hn sel old fl fe fr (by decide) (by omega) good
  refine ⟨X,can,c.trans cls,?_⟩
  by_cases fit : Fits (roots D n) (n+(n-144)) X
  · exact .inl ⟨can,fit⟩
  rcases h with done|⟨_,_,renew⟩
  · exact (fit (done.2.mono (by omega))).elim
  exact .inr ⟨P,Q,pl.trans l,qr.trans r,renew,renew.exception hn sel
    (fl.infix pl.isInfix) (fr.infix qr.isInfix) fit⟩

/-- Unconditional chart reduction of the product via two-sided
turns at the original odd threshold 253. -/
theorem ih10_chart (hn : 252 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (ha : Strip T D 44 A) (hb : Strip T D 44 B) :
    ∃ X, Strip T D (n-144) X ∧ (setData T D).toTower.cls (k+1) X =
      (setData T D).toTower.cls (k+1) (A++B) := by
  obtain ⟨L,E,R,e,_,_,fl,fe,fr⟩ := ih10_input (by omega) sel ha hb
  have old := T.toTower.can_mem k le_rfl (A++B)
  rw [e] at old
  obtain ⟨X,h,c⟩ := iterate hn sel old fl (fe.mono (by decide)) fr
  refine ⟨X,h,c.trans ?_⟩
  rw [← e]
  exact Eq.symm (QuotientGroup.eq.mpr (old_subgroup T D (T.toTower.can_equiv le_rfl _)))

end Burnside253.Paths.WindowTurn
end

-- Burnside253/FastPrepare
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a P U Q V X Y L G R S : Wd m}
    {d₁ d₂ d₃ e₁ e₂ e₃ : Wd m}
theorem surviving38 (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (long : n*a.length ≤ U.length+72*a.length)
    (left : Fits (roots D n) (n+27) P) (right : Fits (roots D n) (n+27) Q)
    (eq : U++S = (List.replicate n a).flatten)
    (cut : ((setData T D).toTower.ctxS (k+1) 10).Type2 P Q (invRev S) L d₁ d₂ d₃ G e₁ e₂ e₃ R)
    (len : 11*a.length ≤ G.length) : Strip T D 69 (T.can k (P++invRev S++Q)) := by
  have pos : 1 ≤ n := by omega
  have ha := (at_root sel pos).mpr rt
  have ax := selected_axioms pos sel
  have hc : ((setData T D).toTower.ctxS (k+1) 10).IsCompl a U (invRev S) :=
    ⟨S,eq,(TowerGlue.winv_linv _).symm⟩
  have size := congrArg List.length eq
  rw [List.length_append,length_flatten_replicate] at size
  have size' := congrArg List.length cut.hv
  rw [FreeGroup.invRev_length,List.length_append,List.length_append] at size'
  have base : d₂++G++(e₁++invRev U) = (List.replicate n (invRev a)).flatten := by
    rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,cut.hv,List.append_assoc _ e₁]
  have fv : FracPower (invRev a) G := ⟨n,d₂,_,base⟩
  obtain ⟨X,A,B,Y,hp,hq,hm⟩ := extend_occ ((setData T D).toTower.ctxS (k+1) 10)
    (L++d₃) G (e₃++R) ⟨_,(at_root sel pos).mpr (rt.inverse le_rfl),fv⟩
  obtain ⟨b,hb,fr⟩ := hm.1
  obtain ⟨N,pref,suff,fg,_⟩ := align pos (rt.inverse le_rfl)
    ((at_root sel pos).mp hb) base (by rw [FreeGroup.invRev_length];omega) fr
  have l : 10*a.length ≤ U.length := by have := Nat.mul_le_mul_right a.length hn; omega
  have u : U.length < n*a.length := by have := rt.prim.length_pos;omega
  rw [← TowerGlue.winv_linv a] at pref suff
  rw [← TowerGlue.winv_linv U] at suff
  rw [← setData_Can_of_le T D le_rfl] at can
  have la := ax.cost_left ha can occ hc l u cut ⟨X,hp.symm⟩ pref
  have lb := ax.cost_right ha can occ hc l u cut ⟨Y,hq.symm⟩ suff
  change A.length < 10*a.length at la
  change B.length < 10*a.length at lb
  have result : Corresponds T D P Q S X (A++G++B) Y :=
    ⟨hm,L,d₁,d₂,d₃,G,e₁,e₂,e₃,R,A,B,cut,hp,hq,rfl⟩
  refine ⟨T.toTower.can_mem k le_rfl _,?_⟩
  rw [result.result,show n+69=n+27+20+22 by omega]
  have fl := left.infix (show L <:+: P from ⟨[],d₁,by simp [cut.hL]⟩)
  have fr := right.infix (show R <:+: Q from ⟨e₂,[],by simp [cut.hR]⟩)
  have ld := side_fit pos sel ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
  have re := side_fit pos sel ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
  apply fit_occ pos sel ((fl.append ld).infix ⟨[],A,by rw [List.nil_append,hp]⟩)
    ((re.append fr).infix ⟨B,[],by rw [List.append_nil,hq]⟩ |>.mono (by omega))
    hm (rt.inverse le_rfl) fg
  · rw [FreeGroup.invRev_length,List.length_append,List.length_append];omega
  rw [FreeGroup.invRev_length,List.length_append,List.length_append]
  have := Nat.mul_le_mul_right a.length (show 186 ≤ n+27+20+22 by omega)
  omega


end Burnside253.Paths.WindowTurn
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a P U Q V X Y L G R S : Wd m}
theorem fast_of_compl (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (upper : U.length ≤ n*a.length+75*a.length)
    (left : Fits (roots D n) (n+27) P) (right : Fits (roots D n) (n+27) Q)
    (hv : TurnCompl n a U V) :
    Strip T D 69 (T.can k (P++V++Q)) ∨
    (n*a.length+2 < U.length+31*a.length ∧ U.length < n*a.length+11*a.length ∧
      True) := by
  have hp := rt.prim.length_pos
  have large : 11*a.length ≤ U.length := by have := Nat.mul_le_mul_right a.length hn;omega
  rcases le_or_gt (U.length+31*a.length) (n*a.length+2) with room|room
  · left
    rcases hv with eq|eq
    · have h : Ready T D P U Q a (invRev V) := ⟨can,rt,occ,eq,by omega,room⟩
      obtain ⟨X,G,Y,turn⟩ := h.exists_corresponding sel
      have res := turn.result
      rw [FreeGroup.invRev_invRev] at res
      rw [res]
      exact (ready sel h turn left right long (by omega)).1
    · rw [eq,List.length_append,length_flatten_replicate] at room
      omega
  rcases lt_or_ge U.length (n*a.length + 11*a.length) with small|big
  · exact .inr ⟨room,small,trivial⟩
  left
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
  obtain ⟨⟨old,fit⟩,_⟩ := erase hn sel rt can occ p (by omega) (by omega) left right
  rw [T.ih6 k le_rfl _ old]
  exact ⟨old,fit.mono (by omega)⟩

theorem fast_prepare (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (upper : U.length ≤ n*a.length+75*a.length)
    (left : Fits (roots D n) (n+27) P) (right : Fits (roots D n) (n+27) Q) :
    ∃ V X, TurnCompl n a U V ∧ T.can k (P++V++Q) = X ∧ X ∈ T.Can k ∧
      (setData T D).toTower.cls (k+1) X = (setData T D).toTower.cls (k+1) (P++U++Q) ∧
      (Strip T D 69 X ∨ (n*a.length+2 < U.length+31*a.length ∧
        U.length < n*a.length+11*a.length ∧ True)) := by
  obtain ⟨V,hv⟩ := complement n pre
  exact ⟨V,_,hv,rfl,T.toTower.can_mem k le_rfl _,turn_class sel rt hv,
    fast_of_compl hn sel rt can occ pre long upper left right hv⟩

end Burnside253.Paths.WindowTurn
end

-- Burnside253/CreditPrevious
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m n k N i j p r t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {A B L : Wd m} {I J : Span} {F : Roots (Fin m × Bool)}
    {O : Config m} {q : ℕ → ℕ}

theorem PriorSmall.index (v : PriorSmall F O.w (q i) (O.s i).start)
    (ix : Index F N q O) (ord : Ordered F N q O) (hi : On N i) :
    On N (i-1) ∧ q (i-1) ≤ q i := by
  obtain ⟨u,K,bar,wide,le,lt,keep,nxt⟩ := v
  obtain ⟨j,hj,rfl,per⟩ := ix.essential wide (keep.essential bar.pos nxt)
  have : j < i := by
    rcases lt_trichotomy j i with h|rfl|h
    · exact h
    · exact (lt_irrefl _ lt).elim
    · exact (not_lt_of_ge (ord.lt _ _ hi hj h).le lt).elim
  have eq : j=i-1 := by
    by_contra bad
    have hk : On N (i-1) := by unfold On at *;omega
    exact nxt _ _ (ord.bar _ hk) (ix.rich45 hk) (ix.strict hj hk (by omega)).1
      (ix.strict hk hi (by omega)).1
  exact eq ▸ And.intro hj (per.le.trans le)

private theorem copy_before (bar : Bar F A r I) (endOn : Bar F A p J)
    (lt : I.start < J.start) (long : J.start+11*p ≤ L.length)
    (a : L <+: A) (b : L <+: B) (wide : Square.Rich F A r I) : Bar F B r I := by
  have c := (bar.contact endOn lt).2
  unfold Span.contact at c
  obtain ⟨_,x,cx,px,rx⟩ := bar
  have := wide.width
  refine Bar.of_long (by omega) cx px (rx.copy (l:=L.length) ?_ (by omega) b.length_le)
  obtain ⟨V,v⟩ := a
  obtain ⟨W,w⟩ := b
  intro i hi
  rw [←v,←w,List.getElem?_append_left hi,List.getElem?_append_left hi]

private theorem copy_prior (bar : Bar F A r I) (endOn : Bar F A p J)
    (lt : I.start < J.start) (long : J.start+11*p ≤ L.length)
    (a : L <+: A) (b : L <+: B) (rich45 : Square.Rich F A r I) :
    Square.Rich F B r I := by
  have c := (bar.contact endOn lt).2
  unfold Span.contact at c
  obtain ⟨x,cx,px,rx,rg⟩ := rich45
  refine ⟨x,cx,px,rx.copy (l:=L.length) ?_ (by omega) b.length_le,rg⟩
  obtain ⟨V,v⟩ := a
  obtain ⟨W,w⟩ := b
  intro i hi
  rw [←v,←w,List.getElem?_append_left hi,List.getElem?_append_left hi]

private theorem copy_full (bar : Bar F A r I) (endOn : Bar F A p J)
    (lt : I.start < J.start) (long : J.start+11*p ≤ L.length)
    (a : L <+: A) (b : L <+: B) (rich45 : Clean50 F A r I) :
    Clean50 F B r I := by
  have c := (bar.contact endOn lt).2
  unfold Span.contact at c
  obtain ⟨x,cx,px,rx,rg⟩ := rich45
  refine ⟨x,cx,px,rx.copy (l:=L.length) ?_ (by omega) b.length_le,rg⟩
  obtain ⟨V,v⟩ := a
  obtain ⟨W,w⟩ := b
  intro i hi
  rw [←v,←w,List.getElem?_append_left hi,List.getElem?_append_left hi]

theorem PriorSmall.transfer (h : PriorSmall F A p I.start) (before : Bar F A p I)
    (after : Bar F B p J) (eq : I.start=J.start) (long : J.start+11*p ≤ L.length)
    (a : L <+: A) (b : L <+: B) : PriorSmall F B p J.start := by
  obtain ⟨u,K,bar,wide,le,lt,keep,nxt⟩ := h
  refine ⟨_,_,copy_before bar before lt (by rw [eq];exact long) a b wide,
    copy_prior bar before lt (by rw [eq];exact long) a b wide,le,by omega,?_,?_⟩
  · rcases keep with full|⟨bound,prev⟩
    · exact .inl (copy_full bar before lt (by rw [eq]; exact long) a b full)
    refine .inr ⟨by omega,?_⟩
    intro r M new_mark large low
    have high : M.start < J.start := by omega
    exact prev _ _ (copy_before new_mark after high long b a large)
      (copy_prior new_mark after high long b a large) low
  intro r M new_mark large low high
  exact nxt _ _ (copy_before new_mark after high long b a large)
    (copy_prior new_mark after high long b a large) low (by omega)

end Burnside253.Paths.Track
end

-- Burnside253/CreditAllowed
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! A site allowed to request a true predecessor in an all-false
state needs a predecessor that survives every registration. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open Square (Span Bar)
open Descending (State Chain entry live next silent)
variable {m n k N i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ}
    {g : Cube T D hn N p O} {A : Chain}

theorem Records.essential_of_request (h : Records g A) (ix : Index (nextRoots T hn) N p O)
    (valid : Incoming.Valid A n) (mix : PairMix T) (lb : 188 ≤ n)
    (hj : On N j) (d : Bool) (ask : Incoming.request n (Incoming.walk A j d) 0 true = true) :
    Essential (nextRoots T hn) O.w (p j) (O.s j) := by
  by_cases full : Marked (nextRoots T hn) O.w (p j) (O.s j) 50
  · exact .inl full
  have small : g.w zero j < 51*p j := by
    unfold Cube.w
    rw [g.start]
    by_contra! big
    exact full (Marked.of_long (ix.bar hj) big)
  have no (block : Cut49.BlocksLeft (nextRoots T hn) O.w (p j) (O.s j) ∨
      Cut49.BlocksRight (nextRoots T hn) O.w (p j) (O.s j)) : False := by
    have row (l r : Bool) : (entry A j).F l false r ≤ 72*(entry A j).p := by
      rw [h.reading _ (h.isOn.mpr hj),h.period _ (h.isOn.mpr hj)]
      have bound := g.blocked_row mix hj small (by rwa [g.start]) (Cube.patch j l false r)
        (by simp [Cube.patch,zero])
      exact_mod_cast bound.le
    have eq := (valid.forced72 (h.isOn.mpr hj) (by omega) (s:=false) row).2 d 0 true
    rw [ask] at eq
    contradiction
  right
  intro r K bar rich45
  have mark : Marked (nextRoots T hn) O.w r K 30 := by
    obtain ⟨x,c,rfl,rd,m⟩ := rich45
    exact Marked.weaken (d:=15) ⟨x,c,rfl,rd,m⟩
  constructor
  · intro lt
    exact lt_of_not_ge (fun ge => no (.inl ⟨_,_,bar,lt,mark,ge⟩))
  · intro lt
    exact lt_of_not_ge (fun ge => no (.inr ⟨_,_,bar,lt,mark,ge⟩))

theorem Records.prior_allowed (h : Records g A) (ix : Index (nextRoots T hn) N p O)
    (valid : Incoming.Valid A n) (mix : PairMix T) (lb : 188 ≤ n)
    (hi : On N i) (hj : On N (i-1)) (sm : p (i-1) ≤ p i)
    (hd : Incoming.allow A n zero i false true = true)
    (quiet : ∀ r J, Bar (nextRoots T hn) O.w r J → Square.Rich (nextRoots T hn) O.w r J →
      (O.s (i-1)).start < J.start → J.start < (O.s i).start → silent A i false) :
    PriorSmall (nextRoots T hn) O.w (p i) (O.s i).start := by
  have hs : ¬silent A i false := by intro hs;simp [Incoming.allow,hs] at hd
  have le : ¬ (entry A i).p < (entry A (next i false)).p := by
    change ¬ (entry A i).p < (entry A (i-1)).p
    rw [h.period i (h.isOn.mpr hi),h.period _ (h.isOn.mpr hj)]
    exact sm.not_gt
  rw [Incoming.allow,ite_eq_right hs,ite_eq_right le] at hd
  have need := h.essential_of_request ix valid mix lb hj false hd
  have lt := ix.lt _ _ hj hi (by have := hi.1;omega)
  refine ⟨_,_,ix.bar hj,ix.rich45 hj,sm,lt,need.predecessor (ix.bar hi) (ix.rich45 hi) lt,?_⟩
  intro r J b large l u
  exact hs (quiet _ _ b large l u)

#print axioms Records.prior_allowed
end Burnside253.Paths.Track
end

-- Burnside253/CreditRequest
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open Square (Span Bar)
open Descending (State Chain entry live next silent)
variable {m n k N i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ}
    {g : Cube T D hn N p O} {A : Chain}

theorem Records.prior_of_allow (h : Records g A) (ix : Index (nextRoots T hn) N p O)
    (valid : Incoming.Valid A n) (mix : PairMix T) (lb : 188 ≤ n)
    (hi : On N i) (hj : On N (i-1)) (sm : p (i-1) ≤ p i)
    (hd : Incoming.allow A n zero i false true = true) :
    PriorSmall (nextRoots T hn) O.w (p i) (O.s i).start := by
  apply h.prior_allowed ix valid mix lb hi hj sm hd
  intro r J b large l u
  have eq : i-1+1 = i := by have := hi.1;omega
  have sep : WideGap (nextRoots T hn) (g.v zero).w ((g.v zero).s (i-1)) ((g.v zero).s (i-1+1)) := by
    rw [eq,g.start]
    exact ⟨_,_,b,l,u,.inl large.width⟩
  have quiet := (h.quiet_hidden (b:=zero) mix hj (by rwa [eq])
    (by simp [zero]) (by simp [zero]) sep).2
  rwa [eq] at quiet

#print axioms Records.prior_of_allow
end Burnside253.Paths.Track
end

-- Burnside253/SoftRawReturnFirst
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The first product in a turn, retained as a canonical word.
The proof splices the actual result with the inverse of the augmented
source along the surviving segment V. Hence it applies to *every*
chosen decomposition of that result. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track
open FreeGroup (invRev)
variable {m n k x : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {L U R a S X G Y Z I P Q A B C V : Wd m}

/-- The augmented source remains in the old canonical language. -/
theorem Ready.augmented (h : Ready T D L U R a S) :
    L++(List.replicate n a).flatten++U++R ∈ T.Can k := by
  obtain ⟨H,eq⟩ : ten a <+: U := S44b.prefix_pow_comparable
    (List.prefix_refl (List.replicate 10 a).flatten) ⟨S,h.eq⟩
    (by rw [ten,length_flatten_replicate];have := h.large;omega)
  have old : L++ten a++(H++R) ∈ T.Can k := by
    have mem := h.can
    rw [←eq] at mem
    simpa only [List.append_assoc] using mem
  have ext := T.ih11 k le_rfl a L (H++R) L (H++R) h.root.prim h.root.red h.root.fresh
    old old (n+10) (by omega)
  rw [flatten_replicate_add] at ext
  rw [←eq]
  simpa only [ten,List.append_assoc] using ext

theorem Ready.back_can (h : Ready T D L U R a S) :
    invRev R++invRev U++(invRev (List.replicate n a).flatten)++invRev L ∈ T.Can k := by
  simpa only [FreeGroup.invRev_append,List.append_assoc] using T.invRev_mem_can le_rfl h.augmented

/-- The separator may have a different period from that of U. -/
theorem Ready.extension_can (h : Ready T D L U R a S)
    (old : ∃ H, Z++H ∈ T.Can k) (mi : Marker T k I) (suf : I <:+ Z)
    (gate : I <:+ (invRev (List.replicate n a).flatten).take x) : Z++(invRev (List.replicate n a).flatten).drop x++invRev L ∈ T.Can k := by
  obtain ⟨H,mem⟩ := old
  obtain ⟨P,pre⟩ := suf
  obtain ⟨Q,pos⟩ := gate
  have aug : invRev R++invRev U++Q++I++((invRev (List.replicate n a).flatten).drop x++invRev L) ∈ T.Can k := by
    rw [List.append_assoc _ Q I,pos,
      List.append_assoc _ ((invRev (List.replicate n a).flatten).take x),←List.append_assoc ((invRev (List.replicate n a).flatten).take x),
      List.take_append_drop]
    simpa only [List.append_assoc] using h.back_can
  rw [←pre] at mem ⊢
  rw [List.append_assoc (P++I)]
  exact splice_marker T le_rfl mi mem aug

private theorem first_splice (hn : 1 ≤ n) (ha : Selection.Root T k a)
    (fr : FracPower a V) (long : 10*a.length ≤ V.length)
    (left : P++V++A ∈ T.Can k) (right : Q++V++B ∈ T.Can k) : P++V++B ∈ T.Can k := by
  obtain ⟨j,M,e⟩ := S44.rot_pow_prefix (k:=10) ha.prim.length_pos fr long
  have b := ha.rotate hn le_rfl j
  rw [← e] at left right ⊢
  simp only [List.append_assoc] at left right ⊢
  simpa only [List.append_assoc] using T.ih11 k le_rfl (a.rotate j) P (M++A) Q (M++B)
    b.prim b.red b.fresh (by rw [List.append_assoc];exact left)
    (by rw [List.append_assoc];exact right) 10 le_rfl

/-- The old canonical first product at the very same cuts that produce
the given occurrence. No uniqueness of triangle decompositions is used. -/
theorem Ready.first_cut (h : Ready T D L U R a S)
    {L' D₁ D₂ D₃ E₁ E₂ E₃ R' : Wd m}
    (cut : ((setData T D).toTower.ctxS (k+1) 10).Type2 L R (invRev S) L' D₁ D₂ D₃ V E₁ E₂ E₃ R')
    (long : 10*a.length ≤ V.length) :
    T.can k (L++(invRev (List.replicate n a).flatten)++invRev L) = L'++D₃++V++E₁++invRev U++invRev L := by
  have power : (invRev (List.replicate n a).flatten) = D₂++V++E₁++invRev U := by
    rw [←h.eq,FreeGroup.invRev_append,cut.hv]
  have fr : FracPower (invRev a) V := by
    refine ⟨n,D₂,E₁++invRev U,?_⟩
    rw [←S41.invRev_pow,power]
    simp only [List.append_assoc]
  have out := cut.hres
  change (setData T D).can k _ = _ at out
  rw [setData_can_of_le T D le_rfl] at out
  have left : L'++D₃++V++(E₃++R') ∈ T.Can k := by
    rw [←List.append_assoc,←out]
    exact T.toTower.can_mem k le_rfl _
  have right : invRev R++invRev U++D₂++V++(E₁++invRev U++invRev L) ∈ T.Can k := by
    have aug := h.back_can
    rw [power] at aug
    simpa only [List.append_assoc] using aug
  have can := first_splice h.pos (h.root.inverse le_rfl) fr
    (by rw [FreeGroup.invRev_length];exact long) left right
  have fixed : L'++D₃++V++E₁++invRev U++invRev L ∈ T.Can k := by
    simpa only [List.append_assoc] using can
  rw [←T.ih6 k le_rfl _ fixed,←setData_can_of_le T D le_rfl]
  apply ((setData T D).toTower.cls_eq_iff le_rfl).mp
  have tr := (setData T D).toTower.triAt_cls (i:=k) cut.triD
  rw [power,cut.hL]
  simp only [(setData T D).toTower.cls_append,←tr,mul_assoc]

/-- The two literal prefixes end at the common cut t = |A|+|V|.
The right loss beyond t is strictly less than |U|+10p. -/
theorem Ready.first (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (corr : Corresponds T D L R S X G Y) :
    ∃ A V B P Q : Wd m, (invRev (List.replicate n a).flatten) = A++V++B ∧ G = P++V++Q ∧
      T.can k (L++(invRev (List.replicate n a).flatten)++invRev L) = X++P++V++B++invRev L ∧
      A.length < 10*a.length ∧ B.length < U.length+10*a.length ∧
      P.length < 10*a.length ∧ 11*a.length ≤ V.length := by
  obtain ⟨hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,cut,hp,hq,rfl⟩ := corr
  obtain ⟨hd,he,lf,_,lv,_⟩ := h.margins sel cut hp hq hm
  refine ⟨d₂,V,e₁++invRev U,P,Q,?_,rfl,?_,hd,?_,lf,lv⟩
  · rw [←h.eq,FreeGroup.invRev_append,cut.hv,List.append_assoc _ e₁]
  · rw [h.first_cut cut (by omega),hp,List.append_assoc _ e₁]
  rw [List.length_append,FreeGroup.invRev_length];omega

end Burnside253.Paths
end
