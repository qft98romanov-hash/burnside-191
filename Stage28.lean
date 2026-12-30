module
public import Stage07
public import Stage12
public import Stage13
public import Stage15
public import Stage17
public import Stage19
public import Stage20
public import Stage22
public import Stage23
public import Stage27

@[expose] public section

-- Burnside253/SoftRawReturn
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Extension to the actual right cut of the surviving complementary
segment. The suffix of the comparison prefix and all newly attached
letters belong to the designated maximal image. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track
open FreeGroup (invRev)
variable {m n k x m₀ : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {L U R a S X G Y Z I P Q A B C V H : Wd m}
local notation "cv" => T.toTower.cls k

/-- Remove the two tails from the first product. -/
theorem Ready.same_first (_h : Ready T D L U R a S)
    (cls : cv Z = cv (L++(invRev (List.replicate n a).flatten).take x))
    (can : Z++(invRev (List.replicate n a).flatten).drop x++invRev L ∈ T.Can k) :
    T.can k (L++invRev (List.replicate n a).flatten++invRev L) =
      Z++(invRev (List.replicate n a).flatten).drop x++invRev L := by
  apply T.toTower.can_eq_of_cls_mem le_rfl can
  rw [T.toTower.cls_append k (Z++_) _,T.toTower.cls_append k Z _,
    cls,←T.toTower.cls_append,←T.toTower.cls_append,List.append_assoc L ((invRev (List.replicate n a).flatten).take x),List.take_append_drop]

/-- A common suffix up to the end of V belongs entirely to the
maximal image. The right extension Q is aligned before invoking
maximality, so the comparison uses the prescribed occurrence. -/
private theorem image_suffix (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a)
    (pow : A++V++B = (List.replicate n a).flatten)
    (lv : 11*a.length ≤ V.length)
    (hm : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc X (P++V++Q) Y)
    (old : H <:+ A++V) (out : H <:+ X++P++V) :
    H.length ≤ P.length+V.length := by
  by_contra! bad
  have common : P++V <:+ X++P++V := ⟨X,(List.append_assoc ..).symm⟩
  obtain ⟨K,hk⟩ := List.suffix_of_suffix_length_le common out (by rw [List.length_append];omega)
  obtain ⟨X',hx⟩ := out
  have split : X = X'++K := by
    rw [←hk,←List.append_assoc X' K,List.append_assoc X] at hx
    exact (List.append_cancel_right hx).symm
  obtain ⟨b,hb,fr⟩ := hm.1
  obtain ⟨N,_,ext,_,_⟩ := align hn rt ((at_root sel hn).mp hb) pow lv fr
  obtain ⟨J,hj⟩ := old
  obtain ⟨J',hj'⟩ := ext
  have f : FracPower a (K++(P++V++Q)++[]) := by
    refine ⟨n+N,J,J',?_⟩
    rw [flatten_replicate_add,←pow,List.append_assoc (A++V),←hj',←hj,←hk]
    simp only [List.append_assoc,List.append_nil]
  have nil := (hm.2 K [] X' Y split (List.nil_append _).symm
    ⟨a,(at_root sel hn).mpr rt,f⟩).1
  rw [←hk,nil,List.nil_append,List.length_append] at bad
  omega

/-- Literal suffix when the partial interval is followed by the rest
of a prefix. No endpoint is required to be strictly internal. -/
private theorem cut_suffix (pw : C = A++B) (le : m₀ ≤ x) (bound : x ≤ A.length) :
    Transport.part C m₀ x ++ A.drop x <:+ A := by
  have part : C.take m₀ ++ Transport.part C m₀ x = C.take x := by
    refine List.append_cancel_right (show _ ++ C.drop x = _ ++ C.drop x from ?_)
    rw [Transport.join C le,List.take_append_drop]
  refine ⟨C.take m₀,?_⟩
  rw [←List.append_assoc,part,pw,List.take_append_of_le_length bound,List.take_append_drop]

/-- Return the literal prefix through the same cut as the old first
product, together with its position inside the maximal turned image. -/
theorem Ready.extension_more (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (corr : Corresponds T D L R S X G Y)
    (short : x + U.length + 10*a.length ≤ n*a.length)
    (cls : cv Z = cv (L++(invRev (List.replicate n a).flatten).take x))
    (can : Z++(invRev (List.replicate n a).flatten).drop x++invRev L ∈ T.Can k)
    (sub : Transport.part (invRev (List.replicate n a).flatten) m₀ x <:+ Z)
    (le : m₀ ≤ x) :
    ∃ t, n*a.length < t + U.length + 10*a.length ∧ t ≤ n*a.length ∧
      Z++Transport.part (invRev (List.replicate n a).flatten) x t <+: X++G ∧
      X.length+(x-m₀) ≤ Z.length := by
  obtain ⟨A,V,B,P,Q,pow,out,first,_,loss,_,big⟩ := h.first sel corr
  let C := invRev (List.replicate n a).flatten
  have sz : C.length = n*a.length := by unfold C;rw [FreeGroup.invRev_length,
    length_flatten_replicate]
  have length := congrArg List.length pow
  change C.length = _ at length
  rw [sz,List.length_append,List.length_append] at length
  let t := (A++V).length
  have lt : t = A.length+V.length := List.length_append
  have enough : x ≤ (A++V).length := by change x ≤ t;omega
  have old := h.same_first cls can
  rw [first] at old
  have attached : Z++(A++V).drop x = X++P++V := by
    have rest := (List.append_cancel_right old).symm
    rw [pow,List.drop_append_of_le_length enough,←List.append_assoc Z] at rest
    exact List.append_cancel_right rest
  have attach : Transport.part C x t = (A++V).drop x := by
    unfold Transport.part C
    rw [pow,List.drop_append_of_le_length enough,
      show t-x = ((A++V).drop x).length by rw [List.length_drop],List.take_left]
  refine ⟨t,by omega,by omega,?_,?_⟩
  · change Z++Transport.part C x t <+: _
    rw [attach,attached,out]
    exact ⟨Q,by simp only [List.append_assoc]⟩
  have hm := corr.1
  rw [out] at hm
  have pw : A++V++B = (List.replicate n (invRev a)).flatten :=
    pow.symm.trans (S41.invRev_pow ..)
  have left := cut_suffix pow le enough
  have right : Transport.part C m₀ x ++ (A++V).drop x <:+ X++P++V := by
    obtain ⟨K,pr⟩ := sub
    refine ⟨K,?_⟩
    rw [←List.append_assoc,←attached]
    exact congrArg (· ++ (A++V).drop x) pr
  have bound := image_suffix h.pos sel (h.root.inverse le_rfl) pw
    (by rw [FreeGroup.invRev_length];exact big) hm left right
  have size := congrArg List.length attached
  change (Transport.part C m₀ x ++ (A++V).drop x).length ≤ _ at bound
  rw [List.length_append,Transport.size (show x ≤ C.length by omega)] at bound
  simp only [List.length_append] at size
  omega

theorem Ready.extension (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (corr : Corresponds T D L R S X G Y)
    (short : x + U.length + 10*a.length ≤ n*a.length)
    (cls : cv Z = cv (L++(invRev (List.replicate n a).flatten).take x))
    (can : Z++(invRev (List.replicate n a).flatten).drop x++invRev L ∈ T.Can k)
    (sub : Transport.part (invRev (List.replicate n a).flatten) m₀ x <:+ Z)
    (le : m₀ ≤ x) :
    Z <+: X++G ∧ X.length+(x-m₀) ≤ Z.length := by
  obtain ⟨_,_,_,pre,inside⟩ := h.extension_more sel corr short cls can sub le
  exact ⟨(List.prefix_append _ _).trans pre,inside⟩

end Burnside253.Paths
end

-- Burnside253/NextWindow
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! The central factor after a single preparation turn, retaining both
inherited ends and the position of the maximal residual reading. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a P U Q V X Y L G R S : Wd m} {F : Roots (Fin m × Bool)}
    {d₁ d₂ d₃ e₁ e₂ e₃ : Wd m}

/-- A short middle or a residual line bounded by two short sides.
In the second case the bound holds for the whole maximal run in the
ambient word, including any extension into the inherited parts. -/
def WideSeamAt (b : ℕ) (F : Roots (Fin m × Bool)) (L M R : Wd m) : Prop :=
    ∃ A G B, M = A++G++B ∧ Fits F.set 20 A ∧ Fits F.set 20 B ∧
      ∃ y s t, F.family.current y ∧ Run (L++M++R) y s t ∧
        s ≤ L.length+A.length ∧ L.length+A.length+G.length ≤ t ∧
        11*y.p ≤ G.length ∧ t < s+b*y.p

def SeamAt (b : ℕ) (F : Roots (Fin m × Bool)) (L M R : Wd m) : Prop :=
  (Fits F.set 60 M ∨ ∃ A B, M=A++B ∧ Fits F.set 20 A ∧ Fits F.set 42 B) ∨
    WideSeamAt b F L M R

theorem SeamAt.of_fit {b : ℕ} {M : Wd m} (f : Fits F.set 60 M) : SeamAt b F L M R :=
  .inl (.inl f)

theorem SeamAt.of_parts {b : ℕ} {A B : Wd m} (f : Fits F.set 20 A) (g : Fits F.set 42 B) :
    SeamAt b F L (A++B) R := .inl (.inr ⟨A,B,rfl,f,g⟩)

theorem SeamAt.of_three {b : ℕ} {A B : Wd m} (f : Fits F.set 20 A)
    (mid : Fits F.set 22 G) (g : Fits F.set 20 B) :
    SeamAt b F L (A++G++B) R := by
  rw [List.append_assoc]
  exact .of_parts f (mid.append g)

abbrev Seam {m : ℕ} := @SeamAt m 93

def SpansAt (b : ℕ) (F : Roots (Fin m × Bool)) (P Q X : Wd m) : Prop :=
  ∃ L M R, X = L++M++R ∧ L <+: P ∧ R <:+ Q ∧ SeamAt b F L M R

abbrev Spans {m : ℕ} := @SpansAt m 93

theorem Spans.restrict_ends (h : Spans F P Q X) (left : P <+: L) (right : Q <:+ R) :
    Spans F L R X := by
  obtain ⟨A,G,B,e,l,r,s⟩ := h
  exact ⟨A,G,B,e,l.trans left,r.trans right,s⟩

theorem Renew.spansAt {b : ℕ} (pos : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (h : Renew D n P Q X) : SpansAt b (nextRoots T pos) P Q X := by
  obtain ⟨L,M,R,e,l,r,_,f⟩ := h
  rw [← nextRoots_eq T D pos sel] at f
  refine ⟨L,M,R,e,l,r,?_⟩
  rcases f with f|⟨_,A,B,_,_,rfl,fa,fb⟩
  · exact .of_fit (f.mono (by decide))
  exact .of_parts fa fb

/-- Identify the exact maximal extension of a surviving middle.
The allowance of twenty extra periods pays for both extensions. -/
theorem residual_wide {b : ℕ} (rate : 93 ≤ b ∨ (Hub.Mix T ∧ 76 ≤ b)) (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (long : n*a.length ≤ U.length+72*a.length)
    (eq : U++S = (List.replicate n a).flatten)
    (cut : ((setData T D).toTower.ctxS (k+1) 10).Type2 P Q (invRev S) L d₁ d₂ d₃ G e₁ e₂ e₃ R)
    (len : 11*a.length ≤ G.length) :
    WideSeamAt b (nextRoots T (by omega)) L (d₃++G++e₃) R := by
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
  have orig := can
  rw [← setData_Can_of_le T D le_rfl] at can
  have la := ax.cost_left ha can occ hc l u cut ⟨X,hp.symm⟩ pref
  have lb := ax.cost_right ha can occ hc l u cut ⟨Y,hq.symm⟩ suff
  change A.length < 10*a.length at la
  change B.length < 10*a.length at lb
  obtain ⟨z,cz,per,run⟩ := run_of_maxOcc (nextRoots_ctx T D pos sel) hm
    ((at_root sel pos).mpr (rt.inverse le_rfl)) fg
  rw [FreeGroup.invRev_length] at per
  have ld := side_fit pos sel ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
  have re := side_fit pos sel ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
  rw [← nextRoots_eq T D pos sel] at ld re
  refine ⟨d₃,G,e₃,rfl,ld,re,
      z,X.length,X.length+(A++G++B).length,cz,?_,?_,?_,by rwa [per],?_⟩
  · have word : L++(d₃++G++e₃)++R = X++(A++G++B)++Y := by
      rw [← List.append_assoc L (d₃++G),List.append_assoc _ e₃ R,hq,← List.append_assoc L d₃,hp]
      simp only [List.append_assoc]
    rw [word];exact run
  · have := congrArg List.length hp
    simp only [List.length_append] at this
    omega
  · have := congrArg List.length hp
    simp only [List.length_append] at this ⊢
    omega
  · simp only [List.length_append]
    rw [per]
    rcases rate with coarse|⟨mix,bound⟩
    · have := Nat.mul_le_mul_right a.length coarse
      omega
    have := Nat.mul_le_mul_right a.length bound
    by_cases room : U.length+31*a.length ≤ n*a.length+2
    · have ready : Ready T D P U Q a S := ⟨orig,rt,occ,eq,
        by have := Nat.mul_le_mul_right a.length hn;omega,room⟩
      have corr : Corresponds T D P Q S X (A++G++B) Y :=
        ⟨hm,L,d₁,d₂,d₃,G,e₁,e₂,e₃,R,A,B,cut,hp,hq,rfl⟩
      have cost := ready.cost8 mix (by omega) sel corr
      rw [List.length_append,List.length_append] at cost
      omega
    omega

theorem residual_seam {b : ℕ} (rate : 93 ≤ b ∨ (Hub.Mix T ∧ 76 ≤ b)) (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (long : n*a.length ≤ U.length+72*a.length)
    (eq : U++S = (List.replicate n a).flatten)
    (cut : ((setData T D).toTower.ctxS (k+1) 10).Type2 P Q (invRev S) L d₁ d₂ d₃ G e₁ e₂ e₃ R)
    (len : 11*a.length ≤ G.length) :
    SpansAt b (nextRoots T (by omega)) P Q (T.can k (P++invRev S++Q)) := by
  have res := cut.hres
  change (setData T D).can k _ = _ at res
  rw [setData_can_of_le T D le_rfl] at res
  exact ⟨L,d₃++G++e₃,R,by rw [res];simp only [List.append_assoc],
    ⟨_,cut.hL.symm⟩,⟨_,cut.hR.symm⟩,.inr (residual_wide rate hn sel rt can occ long eq cut len)⟩

theorem forms_spans {b : ℕ} (rate : 93 ≤ b ∨ (Hub.Mix T ∧ 76 ≤ b)) (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (small : U.length ≤ n*a.length + 11*a.length)
    (hv : TurnCompl n a U V) :
    SpansAt b (nextRoots T (by omega)) P Q (T.can k (P++V++Q)) := by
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
    have short : Fits (roots D n) 22 W ∨ SpansAt b (nextRoots T pos) P Q (T.can k (P++V++Q)) := by
      rcases hv with eq|eq
      · let S := invRev V
        have e : V = invRev S := FreeGroup.invRev_invRev.symm
        rcases le_total (11*a.length) W.length with len|len
        · right
          rw [e] at cut ⊢
          exact residual_seam rate hn sel rt can occ long eq cut len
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
    · exact done
    have d := side_fit pos sel ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
    have e := side_fit pos sel ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
    have res := h.hres
    change (setData T D).can k _ = _ at res
    rw [setData_can_of_le T D le_rfl] at res
    exact Renew.spansAt pos sel ⟨L,D₃++W++E₃,R,by rw [res]; simp only [List.append_assoc],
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
    exact Renew.spansAt pos sel (renew_tail pos sel rt can occ pre large hv small res h.tail ⟨_,h.hL.symm⟩
      (s.append e) (.inr ⟨D₁,H,E₃,h.hL,side_fit pos sel ⟨_,_,_,td,.inl rfl⟩,rfl,s,e⟩))
  · obtain ⟨E₁,E₂,te⟩ := h.triE
    have e := side_fit pos sel ⟨_,_,_,te,.inr (.inr rfl)⟩
    have res := h.hres
    change (setData T D).can k _ = _ at res
    rw [setData_can_of_le T D le_rfl] at res
    exact Renew.spansAt pos sel (renew_tail pos sel rt can occ pre large hv small res h.tail h.hL
      (e.mono (by decide)) (.inl e))


/-- A turn of any of the four forms preserves a seam between subwords
of the original shoulders. No length hypothesis on the shoulders. -/
theorem turn_spansAt {b : ℕ} (rate : 93 ≤ b ∨ (Hub.Mix T ∧ 76 ≤ b)) (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (upper : U.length ≤ n*a.length+75*a.length)
    (hv : TurnCompl n a U V) :
    SpansAt b (nextRoots T (by omega)) P Q (T.can k (P++V++Q)) := by
  have pos : 1 ≤ n := by omega
  have hp := rt.prim.length_pos
  rcases le_or_gt U.length (n*a.length + 11*a.length) with small|big
  · exact forms_spans rate hn sel rt can occ pre long small hv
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
  obtain ⟨x,cx,per,run⟩ := run_of_maxOcc (nextRoots_ctx T D pos sel)
    occ ((at_root sel pos).mpr rt) (show FracPower a _ from ⟨i,pre.isInfix⟩)
  have short := erase_run (d:=n) run (by rw [length_flatten_replicate,per])
  have nil : Fits (nextRoots T pos).set 20 [] := by
    intro b _ W h _
    have := h.length_le
    simp only [List.length_nil] at this
    omega
  have hrate : 76 ≤ b := by rcases rate with h|⟨_,h⟩ <;> omega
  have size := Nat.mul_le_mul_right x.p hrate
  exact ⟨P,V,Q,rfl,List.prefix_refl _,List.suffix_refl _,.inr
    ⟨[],V,[],by simp,nil,nil,x,_,_,cx,short,by simp,by simp,by omega,by omega⟩⟩

theorem turn_spans (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (upper : U.length ≤ n*a.length+75*a.length)
    (hv : TurnCompl n a U V) :
    Spans (nextRoots T (by omega)) P Q (T.can k (P++V++Q)) :=
  turn_spansAt (.inl le_rfl) hn sel rt can occ pre long upper hv

end Burnside253.Paths.WindowTurn
end

-- Burnside253/NextWindowMarks
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! How many entries of a complete list can meet the seam?
The argument includes contact at just one endpoint and an empty seam. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Bar Span marked_bar span)
open Track (Config Index On)
variable {m p q N i j : ℕ} {F : Roots (Fin m × Bool)}
    {L M R X : Wd m} {I J : Span} {O : Config m} {r : ℕ → ℕ}

/-- Endpoints count as contacts. -/
def Meets (L M : Wd m) (I : Span) : Prop :=
  L.length ≤ I.stop ∧ I.start ≤ L.length+M.length

/-- A bar using strictly more than 31 periods on the seam is unique,
and has fewer than 93 periods in the whole word. -/
theorem SeamAt.recognize {b : ℕ} (h : SeamAt b F L M R) :
    ∃ s t, ∀ {p : ℕ} {I : Span}, Bar F (L++M++R) p I →
      max I.start L.length + 31*p < min I.stop (L.length+M.length) →
      I.start = s ∧ I.stop = t ∧ I.width < b*p := by
  rcases h with short|⟨A,G,B,rfl,fa,fb,y,s,t,cy,base,le,ge,_,bound⟩
  · refine ⟨0,0,?_⟩
    rintro p I ⟨_,x,cx,rfl,run⟩ long
    have h : Fits F.set 62 M := by
      rcases short with f|⟨A,B,rfl,fa,fb⟩
      · exact f.mono (by decide)
      exact fa.append fb
    have := inside h cx run.toReads
    omega
  refine ⟨s,t,?_⟩
  rintro p I ⟨_,x,cx,rfl,run⟩ long
  have first := inside (P:=L) (Q:=G++B++R) fa cx
    (show Reads (L++A++(G++B++R)) x I.start I.stop from
      by simpa only [List.append_assoc] using run.toReads)
  have second := inside (P:=L++A++G) (Q:=R) fb cx
    (show Reads (L++A++G++B++R) x I.start I.stop from
      by simpa only [List.append_assoc] using run.toReads)
  simp only [List.length_append] at first second long
  have hp := x.pos
  have wide : max I.start s + 11*x.p < min I.stop t := by omega
  have agree : Match x y (max I.start s) (min I.stop t - max I.start s) :=
    run.common base.toReads (le_max_left ..) (le_max_right ..) (min_le_left ..) (min_le_right ..)
  have eq : x = y := by
    by_contra ne
    have := (Geometry.overlap cx cy ne agree).1
    omega
  subst y
  have a := run.contains base.toReads (by omega) (by omega)
  have b := base.contains run.toReads (by omega) (by omega)
  unfold Span.stop at a b ⊢
  omega

theorem Seam.recognize (h : Seam F L M R) :
    ∃ s t, ∀ {p : ℕ} {I : Span}, Bar F (L++M++R) p I →
      max I.start L.length + 31*p < min I.stop (L.length+M.length) →
      I.start = s ∧ I.stop = t ∧ I.width < 93*p :=
  SeamAt.recognize h

theorem Seam.anchor (h : Seam F L M R) (bar : Bar F (L++M++R) p I)
    (wide : 115*p ≤ I.width) :
    I.start+42*p ≤ L.length ∨ L.length+M.length+42*p ≤ I.stop := by
  obtain ⟨_,_,recognize⟩ := h.recognize
  by_contra! bad
  have hlen : max I.start L.length + 31*p < min I.stop (L.length+M.length) := by
    unfold Span.stop at *
    have := bar.pos
    omega
  have := (recognize bar hlen).2.2
  omega

theorem Seam.large_meets {n : ℕ} (fl : Fits F.set (n+44) L)
    (fr : Fits F.set (n+44) R) (bar : Bar F (L++M++R) p I)
    (large : (n+44)*p < 2*I.width) : L.length < I.stop ∧ I.start < L.length+M.length := by
  obtain ⟨_,x,cx,rfl,run⟩ := bar
  have l := inside (P:=[]) (Q:=M++R) fl cx
    (show Reads ([]++L++(M++R)) x I.start I.stop from
      by simpa only [List.append_assoc,List.nil_append] using run.toReads)
  have r := inside (P:=L++M) (Q:=[]) fr cx
    (show Reads (L++M++R++[]) x I.start I.stop from by simpa using run.toReads)
  have endp := run.bound
  simp only [List.length_append,List.length_nil,Nat.zero_add,Span.stop] at endp l r ⊢
  omega

theorem site_bar (ix : Index F N r O) (hi : On N i) :
    Bar F O.w (r i) (O.s i) := by
  obtain ⟨_,hit,s,per⟩ := ix.label hi
  rw [s,per]
  exact marked_bar hit

/-- Every site strictly between two seam contacts spends less than
eleven periods on each shoulder. -/
theorem between_contacts {t : ℕ} (ix : Index F N r O)
    (hi : On N i) (hj : On N j) (lt : i < t) (gt : t < j)
    (a : Meets L M (O.s i)) (b : Meets L M (O.s j)) :
    ∃ x a, F.family.current x ∧ Run O.w x (O.s t).start (O.s t).stop ∧ x.p = r t ∧
      (O.s t).start ≤ a ∧ a+45*x.p ≤ (O.s t).stop ∧ x.clean a ∧
      L.length < a+10*x.p ∧ a+35*x.p < L.length+M.length := by
  have ht : On N t := ⟨hi.1.trans lt,gt.le.trans hj.2⟩
  obtain ⟨_,x,cx,px,rx⟩ := site_bar ix hi
  obtain ⟨_,y,cy,py,ry⟩ := site_bar ix ht
  obtain ⟨_,z,cz,pz,rz⟩ := site_bar ix hj
  obtain ⟨al,ar⟩ := ix.strict hi ht lt
  obtain ⟨bl,br⟩ := ix.strict ht hj gt
  have l := (rx.ordered_overlap ry cx cy al ar).2.1
  have rr := (ry.ordered_overlap rz cy cz bl br).1
  rw [py] at l rr
  have low := ix.width_lower ht
  have hp := y.pos
  have a' := a.1
  have b' := b.2
  obtain ⟨y',cy',py',ry',rhy'⟩ := ix.rich45 ht
  have good : Marks.Good _ _ ⟨y',(O.s t).start,(O.s t).stop⟩ := ⟨cy',ry',rhy'⟩
  obtain ⟨a₀,h₁,h₂,c⟩ := rhy'
  have b₁ : (O.s i).stop < a₀ + 10*y'.p := good.before cx rx al ar h₁ c
  have b₂ : a₀ + 35*y'.p < (O.s j).start := good.after cz rz bl br h₂ c
  exact ⟨y',a₀,cy',ry',py',h₁,h₂,c,by omega,by omega⟩

private theorem cross_split {A B : Wd m} {x : Line (Fin m × Bool)} {s t a : ℕ}
    (fa : Fits F.set 20 A) (fb : Fits F.set 42 B)
    (cx : F.family.current x) (rx : Run (L++(A++B)++R) x s t)
    (lo : s ≤ a) (hi : a+45*x.p ≤ t)
    (l : L.length < a+10*x.p) (r : a+35*x.p < L.length+(A++B).length) :
    s < L.length+A.length ∧ L.length+A.length+20*x.p < t := by
  have u := inside (P:=L) (Q:=B++R) fa cx
    (show Reads (L++A++(B++R)) x s t from by simpa only [List.append_assoc] using rx.toReads)
  have v := inside (P:=L++A) (Q:=R) fb cx
    (show Reads (L++A++B++R) x s t from by simpa only [List.append_assoc] using rx.toReads)
  simp only [List.length_append] at u v r
  have := x.pos
  omega

private theorem cross_axis {A G B : Wd m} {x y : Line (Fin m × Bool)} {s t a u v : ℕ}
    (fa : Fits F.set 20 A) (fb : Fits F.set 20 B)
    (cy : F.family.current y) (base : Run (L++(A++G++B)++R) y u v)
    (le : u ≤ L.length+A.length) (ge : L.length+A.length+G.length ≤ v)
    (cx : F.family.current x) (rx : Run (L++(A++G++B)++R) x s t)
    (lo : s ≤ a) (hi : a+45*x.p ≤ t) (cl : x.clean a)
    (l : L.length < a+10*x.p) (r : a+35*x.p < L.length+(A++G++B).length)
    (wide : L.length ≤ a ∨ a+40*x.p < L.length+(A++G++B).length) :
    s = u := by
  have fst := inside (P:=L) (Q:=G++B++R) fa cx
    (show Reads (L++A++(G++B++R)) x s t from by simpa only [List.append_assoc] using rx.toReads)
  have snd := inside (P:=L++A++G) (Q:=R) fb cx
    (show Reads (L++A++G++B++R) x s t from by simpa only [List.append_assoc] using rx.toReads)
  simp only [List.length_append] at fst snd r wide
  have hp := x.pos
  have xy : x=y := by
    by_contra ne
    rcases wide with left|right
    · have agr := rx.common base.toReads (l:=a+15*x.p) (r:=a+25*x.p)
        (by omega) (by omega) (by omega) (by omega)
      exact agr.no_clean_left cx cy ne le_rfl (by omega) ((x.clean_mul a 15).mpr cl)
    have agr := rx.common base.toReads (l:=a+20*x.p) (r:=a+30*x.p)
      (by omega) (by omega) (by omega) (by omega)
    exact agr.no_clean_left cx cy ne le_rfl (by omega) ((x.clean_mul a 20).mpr cl)
  subst y
  have := rx.contains base.toReads (by omega) (by omega)
  have := base.contains rx.toReads (by omega) (by omega)
  omega

/-- Thus all the contacts in a complete, ordered list lie in a block
of at most three consecutive indices. -/
theorem Seam.three (h : Seam F L M R) (ix : Index F N r O) (e : O.w = L++M++R)
    (hi : On N i) (hj : On N j) (a : Meets L M (O.s i)) (b : Meets L M (O.s j)) :
    j ≤ i+2 := by
  by_contra! bad
  have lo : On N (i+1) := ⟨by omega,by have := hj.2;omega⟩
  have up : On N (i+2) := ⟨by omega,by have := hj.2;omega⟩
  obtain ⟨x,c,cx,rx,px,lx,hx,kx,ax,bx⟩ :=
    between_contacts ix hi hj (show i < i+1 by omega) (by omega) a b
  obtain ⟨y,d,cy,ry,py,ly,hy,ky,ay,by'⟩ :=
    between_contacts ix hi hj (show i < i+2 by omega) (by omega) a b
  obtain ⟨lt,gt⟩ := ix.strict lo up (by omega)
  rw [e] at rx ry
  have ppos := x.pos
  have qpos := y.pos
  have ov := rx.ordered_overlap ry cx cy lt gt
  have early : L.length < (O.s (i+2)).start := by omega
  have late : (O.s (i+1)).stop < L.length+M.length := by omega
  rcases h with (small|⟨A,B,rfl,fa,fb⟩)|⟨A,G,B,rfl,fa,fb,z,s,t,cz,rz,le,ge,_,_⟩
  · have := inside small cx rx.toReads
    have := x.pos
    omega
  · have a₁ := cross_split fa fb cx rx lx hx ax bx
    have b₁ := cross_split fa fb cy ry ly hy ay by'
    have := (rx.ordered_overlap ry cx cy lt gt).1
    omega
  have p₁ := cross_axis fa fb cz rz le ge cx rx lx hx kx ax bx (.inr (by omega))
  have p₂ := cross_axis fa fb cz rz le ge cy ry ly hy ky ay by' (.inl (by omega))
  omega

end Burnside253.Paths.WindowTurn
end

-- Burnside253/NextWindowPath
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! An iterated product preparation with the inherited shoulders and
the data of the actual last turn. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a P U Q V X Y L E R A B : Wd m}

/-- Recover the phase even on the branch that erases a complete
relator. The remaining tail need not be short. -/
theorem turn_phase (hn : 11 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (hv : TurnCompl n a U V) :
    ∃ i, U <+: (List.replicate i a).flatten := by
  rcases hv with before|after
  · exact ⟨n,_,before⟩
  have pos : 1 ≤ n := by omega
  obtain ⟨b,hb,frac⟩ := occ.1
  have rb := (at_root sel pos).mp hb
  obtain ⟨j,i,pre⟩ := S44b.frac_prefix_rot rb.prim.length_pos frac
  have rc := rb.rotate pos le_rfl j
  have short := (show (List.replicate n a).flatten <+: U from ⟨V,after.symm⟩).trans pre
  have same : a = b.rotate j := by
    by_contra ne
    have big := Nat.mul_le_mul_right a.length hn
    rcases le_total a.length (b.rotate j).length with l|l
    · have h := (Selection.same_overlap rt rc ne l (List.prefix_refl _) short).1
      rw [length_flatten_replicate] at h
      omega
    · have h := (Selection.same_overlap rc rt (Ne.symm ne) l short (List.prefix_refl _)).1
      rw [length_flatten_replicate] at h
      omega
  exact ⟨i,by rw [same];exact pre⟩

/-- The input of the last turn is cut as P ++ x ++ E ++ y ++ Q.
The inherited prefixes and suffixes include the two nonempty pieces
x and y. Their widths and the old and new words are recorded literally. -/
def LastTurn (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (one : 1 ≤ n)
    (A B X : Wd m) : Prop :=
  ∃ P x E y Q a V, P++x <+: A ∧ y++Q <:+ B ∧ 0 < x.length ∧ 0 < y.length ∧
    Fits (roots D n) 62 E ∧ P++(x++E++y)++Q ∈ T.Can k ∧
    Selection.Root T k a ∧ ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q ∧
    (n-72)*a.length < (x++E++y).length ∧ (x++E++y).length ≤ n*a.length+75*a.length ∧
    TurnCompl n a (x++E++y) V ∧ T.can k (P++V++Q) = X ∧
    (setData T D).toTower.cls (k+1) X = (setData T D).toTower.cls (k+1) (P++(x++E++y)++Q) ∧
    Spans (nextRoots T one) P Q X

theorem LastTurn.extend {one : 1 ≤ n} (h : LastTurn T D one A B X) (la : A <+: L) (rb : B <:+ R) :
    LastTurn T D one L R X := by
  obtain ⟨P,x,E,y,Q,a,V,p,q,rest⟩ := h
  exact ⟨P,x,E,y,Q,a,V,p.trans la,q.trans rb,rest⟩

theorem LastTurn.spans {one : 1 ≤ n} (h : LastTurn T D one A B X) : Spans (nextRoots T one) A B X := by
  obtain ⟨P,x,E,y,Q,a,V,p,q,_,_,_,_,_,_,_,_,_,_,_,s⟩ := h
  exact s.restrict_ends ((List.prefix_append _ _).trans p) ((List.suffix_append _ _).trans q)

/-- Refine a single step with the geometry of its actual output,
even when the step terminates in the 85 strip. -/
theorem lastTurn_of_step (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (can : L++E++R ∈ T.Can k) (fl : Fits (roots D n) (n+44) L)
    (fe : Fits (roots D n) 62 E) (fr : Fits (roots D n) (n+44) R)
    (e : L++E++R = P++U++Q)
    (pl : P <+: L) (lp : P.length < L.length) (qr : Q <:+ R) (lq : Q.length < R.length)
    (rt : Selection.Root T k a) (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (over : (n-72)*a.length < U.length) (hv : TurnCompl n a U V) (hx : T.can k (P++V++Q) = X) :
    LastTurn T D (by omega) L R X := by
  obtain ⟨i,pre⟩ := turn_phase (by omega) sel rt occ hv
  have root : a ∈ roots D n := by rw [← nextRoots_eq T D (by omega) sel];exact rt
  have bound := ((fl.append fe).append fr) a root U ⟨P,Q,e.symm⟩ ⟨i,pre.isInfix⟩
  have upper : U.length ≤ n*a.length+75*a.length := by
    simp only [Nat.add_mul] at bound
    omega
  have long : n*a.length ≤ U.length+72*a.length := by rw [Nat.sub_mul] at over;omega
  rw [e] at can
  have sp := turn_spans hn sel rt can occ pre long upper hv
  have cls := turn_class (P:=P) (Q:=Q) sel rt hv
  rw [hx] at sp cls
  obtain ⟨x,rfl⟩ := pl
  obtain ⟨y,rfl⟩ := qr
  rw [List.length_append] at lp lq
  have eq : x++E++y = U := by
    apply List.append_cancel_right (bs:=Q)
    apply List.append_cancel_left (as:=P)
    simpa only [List.append_assoc] using e
  exact ⟨P,x,E,y,Q,a,V,List.prefix_refl _,List.suffix_refl _,by omega,by omega,
    fe,by rwa [eq],rt,by rwa [eq],by rwa [eq],by rwa [eq],by rwa [eq],hx,by rwa [eq],sp⟩

theorem iterate_spans {L E R : Wd m} (hn : 252 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (can : L++E++R ∈ T.Can k) (fl : Fits (roots D n) (n+44) L)
    (fe : Fits (roots D n) 62 E) (fr : Fits (roots D n) (n+44) R) :
    ∃ X, Strip T D (n-144) X ∧ (setData T D).toTower.cls (k+1) X =
      (setData T D).toTower.cls (k+1) (L++E++R) ∧
      (X = L++E++R ∨ LastTurn T D (by omega) L R X) := by
  by_cases good : Fits (roots D n) (n+(n-144)) (L++E++R)
  · exact ⟨_,⟨can,good⟩,rfl,.inl rfl⟩
  obtain ⟨P,U,Q,a,V,X,e,pl,lp,qr,lq,rt,occ,over,hv,hx,old,cls,result⟩ :=
    product_step (by omega) sel can fl fe fr le_rfl (by omega) good
  have final := lastTurn_of_step (by omega) sel can fl fe fr e pl lp qr lq rt occ over hv hx
  rcases result with done|⟨_,_,A,G,B,eq,pa,sc,fit,_⟩
  · exact ⟨X,⟨old,done.2.mono (by omega)⟩,cls,.inr final⟩
  rw [eq] at old cls final
  obtain ⟨Z,hz,c,hist⟩ := iterate_spans hn sel old (fl.infix (pa.trans pl).isInfix)
    fit (fr.infix (sc.trans qr).isInfix)
  refine ⟨Z,hz,c.trans cls,.inr ?_⟩
  rcases hist with rfl|turn
  · exact final
  · exact turn.extend (pa.trans pl) (sc.trans qr)
termination_by L.length
decreasing_by exact lt_of_le_of_lt pa.length_le lp

end Burnside253.Paths.WindowTurn
end

-- Burnside253/NextWindowHub
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Preservation of the two inherited ends in an actual computation of
a canonical product. The old middle and the prepared seam are separate. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn
open Burnside253.Step (withRoots)
open Decided (fixedWords)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {A B L E R U M V X C : Wd m}

/-- Literal input, output and old-rank data for the last preparation
turn. The empty preparation is distinguished by the first alternative. -/
def Origin (T : TowerFull m n 10 0 (k : ℕ∞)) (L E R U M V : Wd m) : Prop :=
  (U=L ∧ M=E ∧ V=R) ∨
    ∃ P x D y Q a W, P++x <+: L ∧ y++Q <:+ R ∧ 0 < x.length ∧ 0 < y.length ∧
      U <+: P ∧ V <:+ Q ∧ Fits (roots (withRoots T) n) 62 D ∧
      P++(x++D++y)++Q ∈ T.Can k ∧ Selection.Root T k a ∧
      ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++D++y) Q ∧
      (n-72)*a.length < (x++D++y).length ∧ (x++D++y).length ≤ n*a.length+75*a.length ∧
      TurnCompl n a (x++D++y) W ∧ T.can k (P++W++Q) = U++M++V ∧
      nextClass T (U++M++V) = nextClass T (P++(x++D++y)++Q)

/-- The product geometry available *before* the final cube is solved.
The word C is the result of solving the cube on U ++ M ++ V. -/
structure Prepared (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (L E R U M V C : Wd m) : Prop where
  origin : Origin T L E R U M V
  left : U <+: L
  right : V <:+ R
  seam : Seam (nextRoots T one) U M V
  band : Track.Flexible T one (U++M++V)
  cls : nextClass T (U++M++V) = nextClass T (L++E++R)
  output : Computed T (U++M++V) C
  fixed : C ∈ fixedWords T

end Burnside253.Paths.Hub
end

-- Burnside253/FastPrecise
section
-- SPDX-License-Identifier: GPL-3.0-only





namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn
open Burnside253.Step (withRoots)
open Decided (fixedWords)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {A B L E R U M V X C : Wd m}

def PreciseOrigin (T : TowerFull m n 10 0 (k : ℕ∞)) (L E R U M V : Wd m) : Prop :=
  (U=L ∧ M=E ∧ V=R) ∨
    ∃ P x D y Q a W, P++x <+: L ∧ y++Q <:+ R ∧ 0 < x.length ∧ 0 < y.length ∧
      U <+: P ∧ V <:+ Q ∧ Fits (roots (withRoots T) n) 62 D ∧
      ((x++D).length + 65*a.length ≤ n*a.length ∧ (D++y).length + 65*a.length ≤ n*a.length) ∧
      P++(x++D++y)++Q ∈ T.Can k ∧ Selection.Root T k a ∧
      ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++D++y) Q ∧
      (n-72)*a.length < (x++D++y).length ∧ (x++D++y).length ≤ n*a.length+75*a.length ∧
      TurnCompl n a (x++D++y) W ∧ T.can k (P++W++Q) = U++M++V ∧
      nextClass T (U++M++V) = nextClass T (P++(x++D++y)++Q)

theorem PreciseOrigin.origin (h : PreciseOrigin T L E R U M V) : Origin T L E R U M V := by
  rcases h with e|⟨P,x,D,y,Q,a,W,l,r,lx,ly,p,q,d,_,rest⟩
  · exact .inl e
  · exact .inr ⟨P,x,D,y,Q,a,W,l,r,lx,ly,p,q,d,rest⟩

end Burnside253.Paths.Hub
end

-- Burnside253/LowerTrail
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

abbrev oldClass (T : TowerFull m n 10 0 (k : ℕ∞)) :=
  (setData T (withRoots T)).toTower.cls k

end Burnside253.Paths.WindowTurn
end

-- Burnside253/Lower234Bridge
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


theorem mix_ten (hn : 1 ≤ n) (rt : Selection.Root T k a)
    (fr : FracPower a W) (size : 10*a.length ≤ W.length)
    (can : P++W++X ∈ T.Can k) (can' : Q++W++Y ∈ T.Can k)
    : P++W++Y ∈ T.Can k := by
  obtain ⟨r,N,pre⟩ := S44b.frac_prefix_rot rt.prim.length_pos fr
  have rr := rt.rotate hn le_rfl r
  obtain ⟨Z,hz⟩ := S44b.prefix_pow_comparable (List.prefix_refl
    (List.replicate 10 (a.rotate r)).flatten) pre
    (by rw [length_flatten_replicate,List.length_rotate];omega)
  rw [← hz] at can can' ⊢
  simp only [← List.append_assoc] at can can' ⊢
  simpa only [List.append_assoc] using
    (T.ih11 k le_rfl _ P (Z++X) Q (Z++Y) rr.prim rr.red rr.fresh
      (by simpa only [List.append_assoc] using can)
      (by simpa only [List.append_assoc] using can') 10 le_rfl)


end Burnside253.Paths.WindowTurn
end

-- Burnside253/LowerRecover
section
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N i j q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {A : Chain}
    {g : Cube T (withRoots T) hn N p O} {L Z R : Wd m} {I : Span}

/-- Once the retained column reaches 88 periods, both comparison
endpoints have their literal widths.  Below this threshold the full
twelve-period estimate still holds, including in the adjusted band. -/
theorem Records.column_price (h : Records g A) (fixed : Incoming.ZeroTest A n)
    (hi : On N i) {a b : Bool} (best : Incoming.Best A n i a b) {s : ℕ}
    (col : (s : ℤ) ≤ (entry A i).F false false b)
    (base : (s : ℤ) ≤ (entry A i).F false false false) :
    (s : ℤ) ≤ (entry A i).F false true false + 12*p i ∧
    (a = false → (s : ℤ) ≤ (entry A i).F false true false ∨ s < 88*p i) := by
  have v := h.force_valid
  have li := h.isOn.mpr hi
  have act (d) : Incoming.Usable A n i d false := by
    have use := v.actual i d
    rwa [Incoming.zero_iff.mpr fixed] at use
  have lo := (v.rectangle li (act false) (act true) best).2.1 true
  have row := v.cheap li (act false) (.inr best.left) b false
  have bestPay := (v.pay_rectangle li (act false) (act true) best).2.1 true
  have rowPay := v.pay_cheap li (act false) (.inr best.left) b false
  rw [Incoming.pay_flip A i false b false false,Incoming.pay_flip A i false b false a] at rowPay
  have tail := Incoming.pay_band A i true false true false
  have front := Incoming.pay_band A i true false false b
  rw [Incoming.zero_iff.mpr fixed] at lo bestPay
  have per : (Incoming.paySite A i false).p = p i := h.period _ li
  simp only [site,Bool.false_eq_true,↓reduceIte,zero,Bool.not_false,Bool.not_true,
    h.period _ li,per] at lo row bestPay rowPay tail front
  constructor
  · omega
  rintro rfl
  omega

end Burnside253.Paths.Track
end

-- Burnside253/FastRecover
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

def RecoveredZero (T : TowerFull m n 10 0 (k : ℕ∞)) (A L : Wd m) (i p c : ℕ) : Prop :=
  ∃ F H R B M C J a, A=F++H++R ∧ F.length ≤ i ∧ L.length ≤ (F++H).length ∧
    2*((F++H).length+B.length) ≤ 2*L.length+c ∧ 32*p ≤ M.length ∧
    Selection.Root T k a ∧ a.length=p ∧ H++B++M <+: (List.replicate n a).flatten ∧
    C++invRev M++J ∈ T.Can k ∧ oldClass T B * oldClass T J = oldClass T R ∧
    ∃ D, D <+: J ∧ D.length = 0 ∧ FracPower (invRev a) (invRev M++D)

end Burnside253.Paths.WindowTurn
end

-- Burnside253/FastQuick
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A bound on the part of a fixed reading before the left cut.
For the right neighbour it is enough to preserve exactly that prefix.
There is no need to preserve the whole marked interval. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k t N i j q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {A : Chain}
    {g : Cube T (withRoots T) hn N p O} {L Z R : Wd m} {I : Span}

theorem quick_full {X Y : Wd m} {r d : ℕ} {J J' K : Span}
    (ed : Square.Side T (withRoots T) r X Y J J')
    (old : Bar (nextRoots T hn) X d K) (size : 11*d ≤ K.width) (bar : Bar (nextRoots T hn) X q I)
    (lt : K.start < I.start) (ord : I.start < J.start)
    (tiny : d < q) (small : r ≤ d)
    (wide : 11*q ≤ I.width)
    (thin : 15*q ≤ I.width ∨ ∀ x, (nextRoots T hn).family.current x → x.p=q →
      Reads X x I.start I.stop → ∀ l r, Reads X x l r → Geometry.Side (nextRoots T hn).family X l r → r ≤ l+4*q) :
    Bar (nextRoots T hn) Y d K := by
  have first := old.smaller_contact bar lt
  have second := bar.smaller_contact (ed.bars rfl hn).1 ord
  unfold Span.contact Span.stop at first second
  obtain ⟨U,V,W,a,S,X',G,Y',ready,corr,_,rfl,rfl,st,_,wd,_⟩ := ed
  obtain ⟨y,z,l,c,e,_,change,_⟩ := ready.left_change rfl corr
  obtain ⟨_,x,cx,rfl,read⟩ := bar
  rw [st] at ord second
  have bound : K.stop < l := by
    by_contra! bad
    unfold Span.stop at bad
    let f := max l I.start
    let t := min I.stop U.length
    have lo : l ≤ f := le_max_left _ _
    have hi : t ≤ U.length := min_le_right _ _
    have sub := read.toReads.restrict (a:=f) (b:=t) (le_max_right ..)
      (by unfold f t Span.stop;omega) (min_le_left ..)
    rcases thin with big|cost
    · have := change.oldSide.bound cx sub lo hi
      unfold t f Span.stop at this
      omega
    have arm : Geometry.Side (nextRoots T hn).family (U++V++W) f t :=
      fun a ha b w h₁ h₂ => change.oldSide a ha b w (lo.trans h₁) (h₂.trans hi)
    have := cost x cx rfl read.toReads _ _ sub arm
    unfold t f Span.stop at this
    omega
  obtain ⟨_,u,cu,pu,run⟩ := old
  refine Bar.of_long size cu pu (run.copy change.same bound ?_)
  exact change.newCut.trans (change.newRead.order.trans change.newRead.bound)

end Burnside253.Paths.Track
end

-- Burnside253/FastEcho
section
-- SPDX-License-Identifier: GPL-3.0-only




namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G C S : Wd m} {I I' : Span}

def Echo (T : TowerFull m n 10 0 (k : ℕ∞)) (A L : Wd m) (s : ℕ) : Prop :=
  ∀ {q B I I'}, Square.Side T (withRoots T) q A B I I' → I.start = s → L <+: B

theorem echo_full_power (lb : 191 ≤ n) (fixed : A ∈ Decided.fixedWords T)
    (eqA : A = P++X++R) (ep : P=L++Z)
    (rt : Selection.Root T k a) (aX : a <+: X)
    (cl : oldClass T Z * oldClass T C = oldClass T D)
    (pow : invRev (List.replicate n a).flatten = C++W)
    (ex : L++D++W++Y ∈ T.Can k)
    (small : C.length ≤ 10*a.length)
    (bar : Bar (nextRoots T hn) A a.length I) (st : I.start=P.length)
    (pref : M <+: W) (limit : M.length ≤ 11*a.length) :
    Echo T A (L++D++M) P.length := by
  intro q F J J' side start
  obtain ⟨_,per⟩ := bar.inject (side.bars rfl hn).1 (st.trans start.symm)
  obtain ⟨P',H,R',b,S,A',G,B',h,t,sz,word,rfl,js,_⟩ := side
  have eqP : P = P' := by
    have l : P <+: A := ⟨X++R,by rw [←List.append_assoc,eqA]⟩
    have r : P' <+: A := ⟨H++R',by rw [←List.append_assoc,word]⟩
    exact (List.prefix_of_prefix_length_le l r (by omega)).eq_of_length (by omega)
  subst P'
  have eqX : X++R=H++R' := by
    have := eqA.symm.trans word
    rw [List.append_assoc,List.append_assoc] at this
    exact List.append_cancel_left this
  have le := h.large
  have bH := S44b.prefix_pow_comparable (S41.pow_prefix_pow b hn)
    (show H <+: _ from ⟨_,h.eq⟩) (by rw [S41.pow_one];omega)
  rw [S41.pow_one] at bH
  have ab : a=b := by
    have pre := aX.trans (List.prefix_append _ R)
    rw [eqX] at pre
    exact (List.prefix_of_prefix_length_le pre (bH.trans (List.prefix_append _ R')) (by omega)).eq_of_length (by omega)
  subst b
  have high := (TailChart.fixed_strip (by omega) fixed).2
  rw [word,←nextRoots_eq T (withRoots T) hn rfl] at high
  have bd := high a rt H (List.infix_append_right.trans List.infix_append_left)
    ⟨n,(show H <+: _ from ⟨_,h.eq⟩).isInfix⟩
  rw [Nat.add_mul] at bd
  have cls : T.toTower.cls k (L++D) = T.toTower.cls k (P++(invRev (List.replicate n a).flatten).take C.length) := by
    rw [pow,List.take_left,ep]
    apply (T.toTower.cls_eq_iff le_rfl).mpr
    rw [←setData_can_of_le T (withRoots T) le_rfl]
    apply ((setData T (withRoots T)).toTower.cls_eq_iff le_rfl).mp
    unfold oldClass at cl
    rw [Tower.cls_append,Tower.cls_append,Tower.cls_append _ _ L Z,←cl,mul_assoc]
  have can : L++D++(invRev (List.replicate n a).flatten).drop C.length++invRev P ∈ T.Can k := by
    rw [pow,List.drop_left]
    have rev := h.back_can
    rw [pow] at rev
    have fp : FracPower (invRev a) W := ⟨n,C,[],by rw [←S41.invRev_pow,pow,List.append_nil]⟩
    have floor := Nat.mul_le_mul_right a.length lb
    have size := congrArg List.length pow
    simp only [FreeGroup.invRev_length,length_flatten_replicate,List.length_append] at size
    exact mix_ten (X:=Y) hn (rt.inverse le_rfl) fp (by rw [FreeGroup.invRev_length];omega)
      ex (Q:=invRev R'++invRev H++C) (by simpa only [List.append_assoc] using rev)
  have floor := Nat.mul_le_mul_right a.length lb
  obtain ⟨u,lo,_,pre,_⟩ := h.extension_more rfl t (by omega) cls can
    (m₀:=C.length) (by simp [Transport.part]) le_rfl
  rw [Transport.part,pow,List.drop_left] at pre
  have keep : M <+: W.take (u-C.length) := List.prefix_of_prefix_length_le pref
    (List.take_prefix _ _) (by have := pref.length_le;rw [List.length_take];omega)
  obtain ⟨E,hE⟩ := keep
  have start : L++D++M <+: L++D++W.take (u-C.length) := ⟨E,by rw [List.append_assoc,hE]⟩
  exact (start.trans pre).trans (List.prefix_append _ _)

theorem echo_from_power (lb : 191 ≤ n) (fixed : A ∈ Decided.fixedWords T)
    (eqA : A = P++X++R) (ep : P=L++Z)
    (rt : Selection.Root T k a) (aX : a <+: X)
    (cl : oldClass T Z * oldClass T C = oldClass T D)
    (pow : invRev (List.replicate n a).flatten = C++W)
    (ex : L++D++W++Y ∈ T.Can k)
    (small : C.length ≤ 10*a.length)
    (bar : Bar (nextRoots T hn) A a.length I) (st : I.start=P.length) :
    Echo T A L P.length := by
  intro q F J J' side start
  exact ((List.prefix_append L D).trans (List.prefix_append _ _)).trans
    (echo_full_power lb fixed eqA ep rt aX cl pow ex small bar st List.nil_prefix
      (by simp) side start)

theorem echo_of_first (lb : 191 ≤ n) (fixed : A ∈ Decided.fixedWords T)
    (eqA : A = P++X++R) (ep : P=L++Z)
    (rt : Selection.Root T k a) (xu : X <+: U) (big : 24*a.length ≤ X.length)
    (cl : oldClass T Z * oldClass T C = oldClass T D)
    (eq : U++invRev (C++W++E) = (List.replicate n a).flatten)
    (ex : L++D++W++E++invRev U++Y ∈ T.Can k)
    (small : C.length ≤ 10*a.length)
    (bar : Bar (nextRoots T hn) A a.length I) (st : I.start=P.length) :
    Echo T A L P.length := by
  have aX := S44b.prefix_pow_comparable (S41.pow_prefix_pow a hn)
    (xu.trans (show U <+: _ from ⟨_,eq⟩)) (by rw [S41.pow_one];omega)
  have pow : invRev (List.replicate n a).flatten = C++(W++E++invRev U) := by
    rw [←eq,FreeGroup.invRev_append,FreeGroup.invRev_invRev];simp only [List.append_assoc]
  rw [S41.pow_one] at aX
  intro q F J J' side start
  exact echo_from_power (Y:=Y) lb fixed eqA ep rt aX cl pow
    (by simpa only [List.append_assoc] using ex) small bar st side start
end Burnside253.Paths.WindowTurn
end

-- Burnside253/ShiftFork
section
-- SPDX-License-Identifier: GPL-3.0-only















/-! A quantitative form of independent correction at the left end. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)

variable {m n k : ℕ}

variable {p i e : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B L U R a S X G Y : Wd m} {I J : Span}

/-- With the natural normalization, the local adjustment of the left end
is the length of one canonicalized product minus three known terms. -/
theorem first_size (r : Ready T D L U R a S) (sel : D.Rel = Selection.nextRel T k)
    {L' d₁ d₂ d₃ V e₁ e₂ e₃ R' P Q : Wd m}
    (cut : ((setData T D).toTower.ctxS (k+1) 10).Type2 L R (invRev S) L' d₁ d₂ d₃ V e₁ e₂ e₃ R')
    (hp : L'++d₃ = X++P) (hq : e₃++R' = Q++Y)
    (hm : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc X (P++V++Q) Y) :
    (T.can k (L++(invRev (List.replicate n a).flatten)++invRev L)).length + d₂.length =
      X.length + L.length + n*a.length + P.length := by
  have big := (r.margins sel cut hp hq hm).2.2.2.2.1
  rw [r.first_cut cut (by omega),hp]
  have size := congrArg List.length r.eq
  have sub := congrArg List.length cut.hv
  simp only [List.length_append,FreeGroup.invRev_length,length_flatten_replicate] at size sub ⊢
  omega

theorem credit_of_first (r : Ready T D L U R a S) (sel : D.Rel = Selection.nextRel T k)
    (corr : Corresponds T D L R S X G Y)
    (saving : X.length + L.length + n*a.length + e ≤
      (T.can k (L++(invRev (List.replicate n a).flatten)++invRev L)).length + 11*a.length + 1) :
    FirstCredit T D (L++U++R) a.length L.length e := by
  intro C E K M side st pre
  have old : Square.Side T D a.length (L++U++R) (X++G++Y) ⟨L.length,U.length⟩ ⟨X.length,G.length⟩ :=
    ⟨_,_,_,_,_,_,_,_,r,corr,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have fixed : X.length = M.start := old.fixed_start side sel st.symm (by
    rw [st,pre])
  replace pre : C.take (L.length+10*a.length) = (L++U++R).take (L.length+10*a.length) := by
    have cut := congrArg (fun W => List.take (L.length+10*a.length) W) pre
    simpa only [List.take_take,Nat.min_eq_left
      (by omega : L.length+10*a.length ≤ L.length+11*a.length)] using cut
  obtain ⟨L',U',R',a',S',X',G',Y',r',w',pa',rfl,rfl,l',x',u',y'⟩ := side
  have ub := r.large
  have ub' := r'.large
  rw [List.append_assoc,List.append_assoc,List.take_length_add_append,
    ← st,l',List.take_length_add_append,List.take_append_of_le_length (by omega),
    List.take_append_of_le_length (by omega)] at pre
  obtain ⟨rfl,same⟩ := List.append_inj pre.symm (by omega)
  have hphase := Square.same_period_prefix r.pos r.eq r'.eq rfl pa'.symm ub same
  subst a'
  obtain ⟨hm,_,_,d₂,_,V,e₁,_,_,_,P,Q,cut,hp,hq,rfl⟩ := w'
  have first := first_size r' sel cut hp hq hm
  have b := (r'.margins sel cut hp hq hm).2.1
  have sum := congrArg List.length r'.eq
  have sub := congrArg List.length cut.hv
  simp only [List.length_append,FreeGroup.invRev_length,length_flatten_replicate] at sum sub y'
  omega
end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k t N i j q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {A : Chain}
    {g : Cube T (withRoots T) hn N p O} {L Z R : Wd m} {I : Span}

private theorem credit_guard {X Y : Wd m} {r : ℕ} {J J' : Span}
    (ed : Square.Side T (withRoots T) r X Y J J')
    (bar : Bar (nextRoots T hn) X q I) (ord : I.start < J.start)
    (wide : 21*q ≤ I.width) :
    SamePrefix X Y I.start ∧ I.start ≤ Y.length := by
  have next := (ed.bars rfl hn).1
  have space : I.start+10*q ≤ J.start := by
    have large := (bar.contact next ord).1
    unfold Span.contact Span.stop at large
    omega
  obtain ⟨U,V,W,a,S,X',G,Y',ready,corr,_,rfl,rfl,st,_,wd,_⟩ := ed
  obtain ⟨y,z,l,c,e,_,change,_⟩ := ready.left_change rfl corr
  obtain ⟨_,x,cx,rfl,read⟩ := bar
  rw [st] at space
  have bound : I.start ≤ l := by
    by_contra! lt
    have short := change.oldSide.bound cx
      (read.restrict (a:=I.start) (b:=I.start+10*x.p)
        le_rfl (by omega) (by unfold Span.stop;omega)) lt.le space
    omega
  exact ⟨fun t h => change.same t (h.trans_le bound),
    bound.trans (change.newCut.trans (change.newRead.order.trans change.newRead.bound))⟩

private theorem credit_column (h : Records g A) (hi : On N i) (hj : On N (i+1))
    (before : (O.s i).start < L.length) (after : L.length ≤ (O.s i).stop)
    (same : SamePrefix O.w (g.v (Function.update zero (i+1) true)).w L.length)
    (fit : L.length ≤ (g.v (Function.update zero (i+1) true)).w.length) :
    ((L.length-(O.s i).start : ℕ) : ℤ) ≤ (entry A i).F false false true := by
  have li := h.isOn.mpr hi
  have tab := h.length_at li (Function.update zero (i+1) true)
  simp only [Sweep.len,site,↓reduceIte,Function.update_self,Function.update_of_ne
    (show i-1 ≠ i+1 by omega),Function.update_of_ne (show i ≠ i+1 by omega)] at tab
  change (entry A i).F false false true = _ at tab
  rw [tab]
  have step := g.next (x:=zero) hj rfl
  rw [g.start] at step
  have start := (step.left i hi (by omega)).same
  obtain ⟨_,x,_,px,prev⟩ := g.pin_start.bar _ hi
  obtain ⟨⟨big,_⟩,y,_,py,now⟩ := (g.valid (Function.update zero (i+1) true)).bar _ hi
  have read := (prev.toReads.restrict le_rfl before.le after).copy same le_rfl fit
  by_cases enough : L.length ≤ (O.s i).start + 10*p i
  · omega
  have eq := eq_of_one (read.common now.toReads (l:=(O.s i).start)
    (r:=(O.s i).start+p i) le_rfl start.ge (by omega) (by unfold Span.stop;omega))
    (px.trans py.symm) (by omega)
  subst y
  have := x.pos
  have := now.contains read (by unfold Span.stop;omega) (by omega)
  unfold Span.stop at this
  omega

theorem Records.cutPrice (h : Records g A) (mix : PairMix T) (lb : 188 ≤ n) (ix : Index (nextRoots T hn) N p O)
    (fixed : Incoming.ZeroTest A n) (e : O.w = L++Z++R)
    (fit : Fits (nextRoots T hn).set 20 Z)
    (bar : Bar (nextRoots T hn) O.w q I) (wide : 21*q ≤ I.width)
    (st : I.start = L.length + Z.length)
    (hi : On N i) (before : (O.s i).start < L.length)
    (after : L.length ≤ (O.s i).stop)
    (floor : 88*p i ≤ L.length-(O.s i).start)
    (keep : On N (i+1) → I.start = (O.s (i+1)).start →
      L <+: (g.v (Function.update zero (i+1) true)).w) :

    let g' := ((g.v (Function.update zero i true)).s i).width
    let s := if p i < q then (O.s i).width else L.length-(O.s i).start
    s ≤ g'+12*p i ∧ (s ≤ g' ∨ PriorSmall (nextRoots T hn) O.w (p i) (O.s i).start) := by
  let s := if p i < q then (O.s i).width else L.length-(O.s i).start
  have v := h.force_valid
  have li := h.isOn.mpr hi
  obtain ⟨a,b,best⟩ := v.best li
  have old : (entry A i).F false false false = ((O.s i).width:ℤ) := by
    rw [← g.start];exact h.length_at li zero
  have col : (s : ℤ) ≤ (entry A i).F false false b := by
    cases b
    · rw [old]; unfold Span.stop at after; unfold s; split <;> omega
    have right := best.right
    rw [Incoming.zero_iff.mpr fixed] at right
    obtain ⟨hj,le⟩ := h.allow_small li true right
    change On N (i+1) at hj
    change p (i+1) ≤ p i at le
    have less := (ix.strict hi hj (by omega)).1
    rcases lt_trichotomy I.start (O.s (i+1)).start with lt|eq|gt
    · have step := g.next (x:=zero) hj rfl
      rw [g.start] at step
      unfold s
      split
      · next small =>
        have other := quick_full step.side (g.pin_start.bar _ hi) (by have := ix.width_lower hi; omega) bar
          (by omega) lt small le (by omega) (.inl (by omega))
        have eq := (other.inject ((g.valid (Function.update zero (i+1) true)).bar _ hi)
          (step.left i hi (by omega)).same).1
        have tab := h.length_at li (Function.update zero (i+1) true)
        simp only [Sweep.len,site,↓reduceIte,Function.update_self,Function.update_of_ne
          (show i-1 ≠ i+1 by omega),Function.update_of_ne (show i ≠ i+1 by omega)] at tab
        change (entry A i).F false false true = _ at tab
        rw [tab,eq]
      obtain ⟨same,bound⟩ := credit_guard step.side bar lt wide
      exact credit_column h hi hj before after (fun t l => same _ (by omega)) (by omega)
    · have same := (bar.inject (g.pin_start.bar _ hj) eq).2
      unfold s
      rw [ite_eq_right (by omega : ¬ p i < q)]
      have kept := keep hj eq
      refine credit_column h hi hj before after ?_ kept.length_le
      obtain ⟨U,u⟩ := kept
      intro t lt
      rw [e,List.append_assoc,←u,List.getElem?_append_left lt,List.getElem?_append_left lt]
    exfalso
    have first := g.pin_start.bar _ hi
    have cur := g.pin_start.bar _ hj
    have v₁ := (first.contact cur less).2
    have v₂ := (cur.contact bar gt).1
    obtain ⟨_,x,cx,px,run⟩ := cur
    rw [e] at run
    have c := inside fit cx run.toReads
    rw [px] at c
    have w := ix.width_lower hj
    unfold Span.contact Span.stop at v₁ v₂
    unfold Span.stop at c after
    omega
  have l : i-1 ≠ i := by have := hi.1;omega
  have htrue := h.length_at li (Function.update zero i true)
  simp only [Sweep.len,site,↓reduceIte,Function.update_self, Function.update_of_ne l, Function.update_of_ne
    (show i+1 ≠ i by omega)] at htrue
  change (entry A i).F false true false = _ at htrue
  have small : s ≤ (O.s i).width := by
    unfold Span.stop at after
    unfold s
    split <;> omega
  have front : 88*p i ≤ s := by
    unfold Span.stop at after
    unfold s
    split <;> omega
  have price := h.column_price fixed hi best col (by omega)
  change s ≤ _ ∧ (s ≤ _ ∨ _)
  refine ⟨by omega,?_⟩
  cases a
  · have := price.2 rfl
    left
    omega
  have left := best.left
  rw [Incoming.zero_iff.mpr fixed] at left
  obtain ⟨hj,le⟩ := h.allow_small li false left
  exact .inr (h.prior_of_allow ix h.force_valid mix lb hi hj le left)

end Burnside253.Paths.Track

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G : Wd m} {I : Span}


end Burnside253.Paths.WindowTurn

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {F H R a S X Y C W b P V Q B U Z J L : Wd m}

private theorem join_six [Splice6 T] (hn : 1 ≤ n) (rb : Selection.Root T k b)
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

/-- The apex also occurs in a second product. The terminal piece E
is cut at the longest common suffix with Z. -/
def EndPiece (T : TowerFull m n 10 0 (k : ℕ∞))
    (D E b K J W : Wd m) (t : ℕ) : Prop :=
  ∃ M G Z, M <+: invRev K ∧ t*b.length ≤ M.length ∧
    FracPower b (invRev J++W++M) ∧
    Z ∈ T.Can k ∧ D++E++G ∈ T.Can k ∧
    T.can k ((D++invRev K)++Z)=D++E++G ∧
    (0<E.length → ∀ P : Wd m, P <:+ D++E++G → P <:+ Z → P.length ≤ G.length)

/-- A second product at its first disagreement on the left. -/
def EndCut (T : TowerFull m n 10 0 (k : ℕ∞)) (D E W b K J : Wd m) : Prop :=
  EndPiece T D E b K J W 12 ∧ (∀ P, P <+: E → P <+: invRev K → P.length=0)

private theorem common_start (X Y : Wd m) :
    ∃ M A B, M++A=X ∧ M++B=Y ∧ (∀ P, P <+: A → P <+: B → P.length=0) := by
  by_cases step : ∃ c A B, [c]++A=X ∧ [c]++B=Y
  · obtain ⟨c,A,B,hx,hy⟩ := step
    obtain ⟨M,L,R,s,t,no⟩ := common_start A B
    rw [←hx,←hy]
    exact ⟨[c]++M,L,R,by rw [List.append_assoc,s],by rw [List.append_assoc,t],no⟩
  refine ⟨[],X,Y,List.nil_append _,List.nil_append _,?_⟩
  intro P left right
  obtain ⟨A,rfl⟩ := left
  obtain ⟨B,rfl⟩ := right
  cases P with
  | nil => rfl
  | cons c M => exact (step ⟨c,M++A,M++B,rfl,rfl⟩).elim
termination_by X.length
decreasing_by rw [←hx];simp

/-- Include in W all the letters shared with the second product. -/
theorem EndPiece.advance {D E E' Y K J W b H U : Wd m}
    (piece : EndPiece T (D++W) E b K J W 22)
    (old : D++W++invRev K ∈ T.Can k)
    (other : K++invRev W++(J++U) ∈ T.Can k)
    (eq : T.can k ((D++W++invRev K)++(K++invRev W++(J++U)))=H)
    (pre : E'++Y=E) (small : E'.length ≤ 10*b.length) :
    ∃ C V K', C++V=E' ∧
      D++(W++C)++invRev K' ∈ T.Can k ∧
      K'++invRev (W++C)++(J++U) ∈ T.Can k ∧
      FracPower b (invRev J++(W++C)) ∧
      T.can k ((D++(W++C)++invRev K')++(K'++invRev (W++C)++(J++U)))=H ∧
      EndCut T (D++(W++C)) V (W++C) b K' J := by
  obtain ⟨M,G,Z,start,ml,freq,z,d,val,last⟩ := piece
  obtain ⟨C,V,O,e0,co,no⟩ := common_start E' (invRev K)
  have ll := congrArg List.length e0
  rw [List.length_append] at ll
  let K' := invRev O
  have eqK : invRev K'=O := FreeGroup.invRev_invRev
  have shared : C++invRev K'=invRev K := by rwa [eqK]
  have hL : D++(W++C)++invRev K'=D++W++invRev K := by
    rw [←shared];simp only [List.append_assoc]
  have hR : K'++invRev (W++C)++(J++U)=K++invRev W++(J++U) := by
    have t := congrArg invRev shared
    rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,FreeGroup.invRev_invRev] at t
    rw [FreeGroup.invRev_append,←List.append_assoc K' (invRev C) (invRev W),t]
  obtain ⟨M',eqM⟩ := List.prefix_of_prefix_length_le
    (show C <+: invRev K from ⟨O,co⟩) start (by omega)
  have lk := congrArg List.length eqM
  rw [List.length_append] at lk
  have freq' : FracPower b (invRev J++(W++C)++M') := by
    rw [←eqM] at freq
    simpa only [List.append_assoc] using freq
  have freq0 : FracPower b (invRev J++(W++C)) :=
    Sec72.fracPower_infix freq' List.infix_append_left
  have hD : D++(W++C)++V++(Y++G) = D++W++E++G := by
    rw [←pre,←e0];simp only [List.append_assoc]
  refine ⟨C,V,K',e0,by rwa [hL],by rwa [hR],freq0,by rwa [hL,hR],?_,?_⟩
  · refine ⟨M',Y++G,Z,?_,by omega,freq',z,by rwa [hD],by rwa [hL,hD],?_⟩
    · obtain ⟨O',s⟩ := start
      rw [←eqM,List.append_assoc,←shared] at s
      exact ⟨_,List.append_cancel_left s⟩
    intro pos P pv pz
    rw [hD] at pv
    have s := congrArg List.length pre
    rw [List.length_append] at s ⊢
    have := last (by omega) P pv pz
    omega
  rw [eqK];exact no


def LongArm (T : TowerFull m n 10 0 (k : ℕ∞)) (A D W b E : Wd m) : Prop :=
  ∃ K J U, D++W++invRev K ∈ T.Can k ∧ K++invRev W++(J++U)∈T.Can k ∧
    FracPower b (invRev J++W) ∧ 24*b.length ≤ J.length ∧
    T.can k ((D++W++invRev K)++(K++invRev W++(J++U)))=A ∧
    EndCut T (D++W) E W b K J

end Burnside253.Paths.WindowTurn

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G : Wd m} {I : Span}


def Bridge213 (T : TowerFull m n 10 0 (k : ℕ∞)) (q : ℕ) (Z R D W : Wd m) : Prop :=
  ∃ C K X b H, oldClass T Z * oldClass T C = oldClass T D ∧
    K++invRev W++(invRev C++R) ∈ T.Can k ∧
    K++invRev W++(invRev D++H) ∈ T.Can k ∧ X <+: R ∧ 2*q ≤ X.length ∧
    Selection.Root T k b ∧ b.length=q ∧ FracPower b (invRev X++C++W)

def BridgeWithPrefix (T : TowerFull m n 10 0 (k : ℕ∞)) (q : ℕ) (L Z R D W E : Wd m) : Prop :=
  ∃ C K X b, oldClass T Z * oldClass T C = oldClass T D ∧
    K++invRev W++(invRev C++R) ∈ T.Can k ∧
    K++invRev W++(invRev D++invRev L) ∈ T.Can k ∧ X <+: R ∧ 24*q ≤ X.length ∧
    Selection.Root T k b ∧ b.length=q ∧ FracPower b (invRev X++C++W) ∧
    EndPiece T (L++D++W) E b K (invRev C++X) W 22

theorem BridgeWithPrefix.simple (h : BridgeWithPrefix T q L Z R D W E) :
    Bridge213 T q Z R D W := by
  obtain ⟨C,K,X,b,t,r,s,pre,len,root,eq,f,_⟩ := h
  exact ⟨C,K,X,b,invRev L,t,r,s,pre,by omega,root,eq,f⟩

theorem BridgeWithPrefix.recover (h : BridgeWithPrefix T q L Z R D W E)
    (can : L++Z++R ∈ T.Can k)
    {Y E' : Wd m} (cut : E'++Y=E) (short : E'.length ≤ 10*q) :
    ∃ b C V, C++V=E' ∧ Selection.Root T k b ∧ b.length=q ∧ FracPower b (W++C) ∧
      LongArm T (L++Z++R) (L++D) (W++C) b V := by
  obtain ⟨C,K,X,b,t,r,s,⟨U,x⟩,len,root,eq,f,piece⟩ := h
  let J := invRev C++X
  have old : L++D++W++invRev K ∈ T.Can k := by
    have hs := T.invRev_mem_can le_rfl s
    simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc] using hs
  have back : K++invRev W++(J++U) ∈ T.Can k := by simpa only [J,List.append_assoc,x] using r
  have recov : T.can k ((L++D++W++invRev K)++(K++invRev W++(J++U)))=L++Z++R := by
    trans T.can k (L++Z++R)
    swap
    · exact T.ih6 k le_rfl _ can
    rw [← setData_can_of_le T (withRoots T) le_rfl]
    apply ((setData T (withRoots T)).toTower.cls_eq_iff le_rfl).mp
    unfold oldClass at t
    rw [←x]
    simp only [J,Tower.cls_append,Tower.cls_invRev,←t]
    group
  obtain ⟨D',V,K',d,old',back',f',eq',finish⟩ := piece.advance old back recov cut
    (by rw [eq];exact short)
  exact ⟨b,D',V,d,root,eq,Sec72.fracPower_infix f' List.infix_append_right,
    K',J,U,old',back',f',by unfold J;rw [List.length_append,eq];omega,eq',finish⟩

theorem bridge_left213 {H₀ E G Q : Wd m} (hn : 1 ≤ n) (rt : Selection.Root T k a)
    (can : P++R ∈ T.Can k)
    (cl : oldClass T Z * oldClass T B = oldClass T D)
    (pre : X <+: R) (xu : X <+: U) (big : 24*a.length ≤ X.length)
    (eq : U++invRev (B++W++H₀) = (List.replicate n a).flatten)
    (ex : L++D++W++H₀++invRev U++Y ∈ T.Can k)
    (canU : P++U++Q ∈ T.Can k)
    (canV : L++D++W++E++G ∈ T.Can k)
    (rc : oldClass T H₀ * oldClass T Q = oldClass T (E++G))
    (endp : 0<E.length → ∀ V : Wd m, V <:+ L++D++W++E++G → V <:+ P++U++Q → V.length ≤ G.length) :
    BridgeWithPrefix T a.length L Z R D W E := by
  have long := S44b.prefix_pow_comparable (List.prefix_refl (List.replicate 10 a).flatten)
    (show X <+: (List.replicate n a).flatten from xu.trans ⟨_,eq⟩)
    (by rw [length_flatten_replicate];omega)
  obtain ⟨J,ej⟩ := long.trans pre
  have ext : P++(List.replicate n a).flatten++R ∈ T.Can k := by
    rw [← ej] at can ⊢
    rw [← List.append_assoc] at can ⊢
    rw [List.append_assoc P,← flatten_replicate_add]
    exact T.ih11 k le_rfl a P J P J rt.prim rt.red rt.fresh can can (n+10) (by omega)

  have u : FracPower a U := ⟨n,(show U <+: _ from ⟨_,eq⟩).isInfix⟩
  have old : P++U++(invRev H₀++invRev W++(invRev B++R)) ∈ T.Can k := by
    rw [← eq,FreeGroup.invRev_append,FreeGroup.invRev_append] at ext
    simpa only [List.append_assoc] using ext
  have other : invRev Y++U++(invRev H₀++invRev W++(invRev D++invRev L)) ∈ T.Can k := by
    have z := T.invRev_mem_can le_rfl ex
    simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc] using z
  have mixed := mix_ten hn rt u (by have := xu.length_le;omega) old other
  refine ⟨B,P++U++invRev H₀,X,invRev a,cl,?_,?_,pre,by omega,rt.inverse le_rfl,
    FreeGroup.invRev_length,?_,?_⟩
  · simpa only [List.append_assoc] using old
  · simpa only [List.append_assoc] using mixed
  · obtain ⟨F,f⟩ := xu
    refine ⟨n+n,B++W++H₀++invRev F,H₀++invRev U,?_⟩
    rw [flatten_replicate_add,← S41.invRev_pow,← eq,← f]
    simp only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
  · let M := H₀++invRev U
    refine ⟨M,G,P++U++Q,?_,?_,?_,canU,canV,?_,endp⟩
    · simp only [M,FreeGroup.invRev_append,FreeGroup.invRev_invRev,←List.append_assoc]
      exact List.prefix_append _ _
    · have := xu.length_le
      unfold M
      rw [FreeGroup.invRev_length,List.length_append,FreeGroup.invRev_length]
      omega
    · obtain ⟨F,f⟩ := xu
      refine ⟨n+n,B++W++H₀++invRev F,[],?_⟩
      rw [flatten_replicate_add,← S41.invRev_pow,← eq,← f]
      simp only [M,← f,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc,List.append_nil]
    · trans T.can k (L++D++W++E++G)
      swap
      · exact T.ih6 k le_rfl _ canV
      rw [← setData_can_of_le T (withRoots T) le_rfl]
      apply ((setData T (withRoots T)).toTower.cls_eq_iff le_rfl).mp
      unfold oldClass at rc
      rw [List.append_assoc (L++D++W) E G,Tower.cls_append _ _ _ (E++G),←rc]
      simp only [Tower.cls_append,Tower.cls_invRev]
      group

end Burnside253.Paths.WindowTurn

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G : Wd m} {I : Span}

theorem double_read_zero (hn : 1 ≤ n) (ha : Selection.Root T k a)
    (hb : Selection.Root T k b) (lt : a.length ≠ b.length)
    (fa : FracPower a W) (fb : FracPower b W) :
    W.length < 11*a.length ∧ W.length < 11*b.length ∧ W.length < a.length+b.length := by
  obtain ⟨r,x⟩ := (frac_iff ha.prim [] W []).mp fa
  obtain ⟨s,y⟩ := (frac_iff hb.prim [] W []).mp fb
  have cx : (nextRoots T hn).family.current (lineOf a ha.prim r) := ⟨_,ha,r,rfl⟩
  have cy : (nextRoots T hn).family.current (lineOf b hb.prim s) := ⟨_,hb,s,rfl⟩
  have ne : lineOf a ha.prim r ≠ lineOf b hb.prim s := fun e =>
    lt (congrArg Line.p e)
  have z := overlap cx cy ne (x.common y le_rfl le_rfl le_rfl le_rfl)
  have z₂ := overlap cy cx ne.symm (y.common x le_rfl le_rfl le_rfl le_rfl)
  rw [Nat.add_sub_cancel_left] at z z₂
  exact ⟨z.1,z₂.1,z.2.1⟩


end Burnside253.Paths.WindowTurn

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {F H R a S X Y C W b P V Q B U Z J L : Wd m}

/-- Recovery with the exact right cut. The restored arm cannot be
extended through the left block by even one symbol. -/
def ExactArm (T : TowerFull m n 10 0 (k : ℕ∞)) (A D W b : Wd m) : Prop :=
  ∃ K J U, D++W++invRev K ∈ T.Can k ∧ K++invRev W++(J++U)∈T.Can k ∧
    FracPower b (invRev J++W) ∧ 12*b.length ≤ J.length ∧
    T.can k ((D++W++invRev K)++(K++invRev W++(J++U)))=A ∧
    (∀ P : Wd m, P <:+ D++W++invRev K → P <:+ invRev (K++invRev W++(J++U)) →
      P.length ≤ (W++invRev K).length)

/-- The overlap U is located at the two seams. -/
def ClosedArm (T : TowerFull m n 10 0 (k : ℕ∞)) (A D W b E : Wd m) : Prop :=
  ∃ K J U, D++W++invRev K ∈ T.Can k ∧ K++invRev W++(J++U)∈T.Can k ∧
    FracPower b (invRev J++W) ∧ 12*b.length ≤ J.length ∧
    T.can k ((D++W++invRev K)++(K++invRev W++(J++U)))=A ∧
    (∀ P : Wd m, P <:+ D++W++invRev K → P <:+ invRev (K++invRev W++(J++U)) →
      P.length ≤ (W++invRev K).length) ∧
    EndCut T (D++W) E W b K J

theorem ClosedArm.exactArm {E : Wd m} (arm : ClosedArm T X Y W b E) :
    ExactArm T X Y W b := by
  obtain ⟨K,J,U,c,d,f,t,e,x,_⟩ := arm
  exact ⟨K,J,U,c,d,f,t,e,x⟩

theorem ExactArm.simple (x : ExactArm T X Y W b) : RecoverArm T X Y W b := by
  obtain ⟨K,J,U,c,d,f,t,e,_⟩ := x
  exact ⟨K,J,U,c,d,f,t,e⟩

private theorem exact_join {A L U B K J : Wd m}
    (test : ∀ V, V <+: invRev B → V <+: J → 0 < V.length → False)
    (pos : 0 < B.length)
    (P : Wd m) (left : P <:+ A++(L++B)++U++invRev K)
    (right : P <:+ invRev (K++invRev U++J)) :
    P.length ≤ (U++invRev K).length := by
  by_contra! large
  have l := prefix_invRev_of_suffix left
  have r := prefix_invRev_of_suffix right
  rw [FreeGroup.invRev_invRev] at r
  simp only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,← List.append_assoc] at l
  have short : K++invRev U <+: invRev P := List.prefix_of_prefix_length_le
    (List.prefix_append _ J) r (by simp only [List.length_append,FreeGroup.invRev_length] at large ⊢;omega)
  obtain ⟨V,eq⟩ := short
  have len := congrArg List.length eq
  simp only [List.length_append,FreeGroup.invRev_length] at large len
  rw [←eq] at l r
  have first : V <+: J := by
    obtain ⟨S,s⟩ := r
    rw [List.append_assoc] at s
    exact ⟨S,List.append_cancel_left s⟩
  have second : V <+: invRev B++invRev L++invRev A := by
    obtain ⟨S,s⟩ := l
    simp only [List.append_assoc] at s
    exact ⟨S,by simpa only [List.append_assoc] using List.append_cancel_left (List.append_cancel_left s)⟩
  apply test (V.take 1) _ ((List.take_prefix _ _).trans first) (by rw [List.length_take];omega)
  exact List.prefix_of_prefix_length_le ((List.take_prefix _ _).trans second)
    ((List.prefix_append _ _).trans (List.prefix_append _ _)) (by rw [List.length_take,FreeGroup.invRev_length];omega)

/-- Moving the cut along the same periodic segment leaves a literal occurrence of the
second period. This uses canonical equality and the six-copy splice at the first period. -/
theorem LongArm.recut [Splice6 T] {E₀ : Wd m} (h : LongArm T (F++H++R) (F++C) W b E₀)
    (hn : 1 ≤ n) (rt : Selection.Root T k a)
    (sub : C++W <+: (List.replicate n a).flatten)
    (eq : H++B++U=C++W) (large : 6*a.length ≤ U.length)
    (size : U.length ≤ 12*b.length)
    (other : Z++invRev U++J ∈ T.Can k)
    (cls : oldClass T B * oldClass T J = oldClass T R)
    (pos : 0<B.length)
    (test : ∀ V, V <+: invRev B → V <+: J → 0<V.length → False) :
    FracPower b U ∧ ClosedArm T (F++H++R) (F++(H++B)) U b E₀ := by
  obtain ⟨K,J₀,X,first,second,pow,deep,pr,endp⟩ := h
  have pre : H++B++U <+: (List.replicate n a).flatten := eq ▸ sub
  have fp : FracPower a U := ⟨n,List.infix_append_right.trans pre.isInfix⟩
  have move : F++(H++B)++U = F++C++W := by
    rw [List.append_assoc F,eq,←List.append_assoc]
  rw [←move] at first pr endp
  have rev : K++invRev U++invRev (F++(H++B)) ∈ T.Can k := by
    simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc] using T.invRev_mem_can le_rfl first
  have seen := join_six hn (rt.inverse le_rfl) (fracPower_invRev fp)
    (List.infix_refl _) (by simpa only [FreeGroup.invRev_length]) rev other
  have cc : oldClass T ((F++(H++B)++U++invRev K)++(K++invRev W++(J₀++X))) =
      oldClass T (F++H++R) := by
    unfold oldClass
    apply ((setData T (withRoots T)).toTower.cls_eq_iff le_rfl).mpr
    rw [setData_can_of_le T (withRoots T) le_rfl,pr]
    exact (T.ih6 k le_rfl _ (pr ▸ T.toTower.can_mem k le_rfl _)).symm
  have tied : oldClass T (K++invRev U++J) = oldClass T (K++invRev W++(J₀++X)) := by
    apply mul_left_cancel (a:=oldClass T (F++(H++B)++U++invRev K))
    unfold oldClass at *
    rw [← Tower.cls_append,← Tower.cls_append,cc]
    simp only [Tower.cls_append,Tower.cls_invRev,← cls]
    group
  have same : K++invRev U++J = K++invRev W++(J₀++X) := by
    have p := ((setData T (withRoots T)).toTower.cls_eq_iff le_rfl).mp tied
    rw [setData_can_of_le T (withRoots T) le_rfl,T.ih6 _ le_rfl _ seen,T.ih6 _ le_rfl _ second] at p
    exact p
  have cut : invRev U++J=invRev W++J₀++X := by
    simp only [List.append_assoc] at same ⊢
    exact List.append_cancel_left same
  obtain ⟨J₁,t⟩ := List.prefix_of_prefix_length_le
    (show invRev U <+: invRev W++J₀++X from ⟨J,cut⟩)
    (List.prefix_append (invRev W++J₀) X) (by simp only [List.length_append,FreeGroup.invRev_length];omega)
  have e : invRev J₁++U=invRev J₀++W := by
    simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev] using congrArg invRev t
  have freq : FracPower b (invRev J₁++U) := e.symm ▸ pow
  have big : 12*b.length ≤ J₁.length := by
    have s := congrArg List.length t
    simp only [FreeGroup.invRev_length,List.length_append] at s
    omega
  have keep : K++invRev U++(J₁++X)=K++invRev W++(J₀++X) := by
    rw [List.append_assoc K,←List.append_assoc (invRev U),t,List.append_assoc,List.append_assoc]
  refine ⟨Sec72.fracPower_infix freq List.infix_append_right,
    K,J₁,X,first,by rw [keep];exact second,freq,big,by rw [keep];exact pr,?_,?_⟩
  · rw [keep,←same]
    exact exact_join test pos
  obtain ⟨⟨M,G,Z,x,y,power,rest⟩,none⟩ := endp
  exact ⟨⟨M,G,Z,x,y,by rw [e];exact power,rest⟩,none⟩


/-- A short right correction of a bar determines the exact second overlap.
The cut given by the original drawing need not be the correct one. -/
theorem LongArm.locate [Splice6 T] {E₀ : Wd m} (h : LongArm T (F++H++R) (F++C) W b E₀)
    (hn : 1 ≤ n) (rt : Selection.Root T k a) (rb : Selection.Root T k b)
    (lt : a.length < b.length)
    (sub : C++W <+: (List.replicate n a).flatten)
    (freq : FracPower b W)
    (late : H.length+B.length+6*a.length < C.length+W.length)
    (early : C.length ≤ H.length+10*a.length)
    (small : B.length < 10*a.length)
    (pre : H++B++V <+: (List.replicate n a).flatten)
    (wide : 32*a.length ≤ V.length)
    (other : Z++invRev V++J ∈ T.Can k)
    (cls : oldClass T B * oldClass T J = oldClass T R)
    (pos : 0<B.length)
    (test : ∀ V, V <+: invRev B → V <+: J → 0<V.length → False) :
    ∃ U, H++B++U=C++W ∧ 6*a.length < U.length ∧ U.length < 11*a.length ∧
      FracPower b U ∧ ClosedArm T (F++H++R) (F++(H++B)) U b E₀ := by
  have fw : FracPower a W := ⟨n,List.infix_append_right.trans sub.isInfix⟩
  obtain ⟨u,_,v⟩ := double_read_zero hn rt rb lt.ne fw freq
  have last := List.prefix_of_prefix_length_le sub pre
    (by simp only [List.length_append];omega)
  obtain ⟨U,eq⟩ := List.prefix_of_prefix_length_le (List.prefix_append (H++B) V |>.trans pre) sub
    (by simp only [List.length_append];omega)
  have len := congrArg List.length eq
  simp only [List.length_append] at len
  obtain ⟨E,e⟩ := last
  rw [←eq,List.append_assoc] at e
  have vv := List.append_cancel_left e
  have other' : Z++invRev E++invRev U++J ∈ T.Can k := by
    rw [←vv,FreeGroup.invRev_append,←List.append_assoc Z] at other
    exact other
  obtain ⟨fr,new⟩ := h.recut hn rt sub eq (by omega) (by omega) other' cls pos test
  have fU : FracPower a U := ⟨n,List.infix_append_right.trans (show H++B++U <+: (List.replicate n a).flatten by rwa [eq]).isInfix⟩
  exact ⟨U,eq,by omega,(double_read_zero hn rt rb lt.ne fU fr).1,fr,new⟩

#print axioms LongArm.locate
end Burnside253.Paths.WindowTurn

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G : Wd m} {I : Span}

theorem Bridge213.reject_zero (h : Bridge213 T q Z R D W)
    (hn : 1 ≤ n) (hb : Selection.Root T k b) (le : b.length ≠ q) (strong : b.length ≤ W.length+q)
    (dx : D++W = P++U)
    (size : 11*b.length ≤ U.length ∨ (q < b.length ∧ 10*b.length ≤ U.length))
    (can : K++invRev U++J ∈ T.Can k)
    (cl : oldClass T P * oldClass T J = oldClass T (Z++R))
    (vf : V <+: J) (lv : V.length=0*b.length) (fr : FracPower (invRev b) (invRev U++V)) : False := by
  obtain ⟨C,G,X,a,H,t,old,new,sub,big,ha,per,fa⟩ := h
  have same : oldClass T (invRev U++J) = oldClass T (invRev (C++W)++R) := by
    have t' : oldClass T Z * oldClass T (C++W) = oldClass T P * oldClass T U := by
      unfold oldClass at *
      rw [Tower.cls_append,← mul_assoc,t,← Tower.cls_append,dx,Tower.cls_append]
    unfold oldClass at *
    rw [Tower.cls_append] at cl
    rw [Tower.cls_append,Tower.cls_append _ _ _ R,Tower.cls_invRev,Tower.cls_invRev]
    apply mul_left_cancel (a:= (setData T (withRoots T)).toTower.cls k P * (setData T (withRoots T)).toTower.cls k U)
    conv_rhs => rw [← t']
    simp only [mul_assoc,mul_inv_cancel_left]
    exact cl
  have fresh : G++invRev U++(invRev P++H) ∈ T.Can k := by
    have v := congrArg invRev dx
    rw [FreeGroup.invRev_append,FreeGroup.invRev_append] at v
    rw [List.append_assoc G,← List.append_assoc (invRev W),v] at new
    simpa only [List.append_assoc] using new
  have old' : G++(invRev (C++W)++R) ∈ T.Can k := by
    simpa only [FreeGroup.invRev_append,List.append_assoc] using old
  have shifted := mix_ten hn (hb.inverse le_rfl)
    (Sec72.fracPower_infix fr List.infix_append_left)
    (by simp only [FreeGroup.invRev_length];omega) fresh can
  rw [List.append_assoc] at shifted
  have eq : T.can k (G++(invRev U++J)) = T.can k (G++(invRev (C++W)++R)) := by
    rw [← setData_can_of_le T (withRoots T) le_rfl]
    apply ((setData T (withRoots T)).toTower.cls_eq_iff le_rfl).mp
    unfold oldClass at same
    rw [Tower.cls_append,Tower.cls_append _ _ G _,same]
  rw [T.ih6 k le_rfl _ shifted,T.ih6 k le_rfl _ old'] at eq
  have agree := List.append_cancel_left eq
  have f₁ : invRev U++V <+: invRev (C++W)++R := by
      obtain ⟨N,ne⟩ := vf
      exact ⟨N,by rw [List.append_assoc,ne,agree]⟩
  have f₂ : invRev (C++W)++X <+: invRev (C++W)++R := by
      obtain ⟨E,h⟩ := sub
      exact ⟨E,by rw [List.append_assoc,h]⟩
  have rev := fracPower_invRev fa
  rw [List.append_assoc,FreeGroup.invRev_append,FreeGroup.invRev_invRev] at rev
  rcases le_total (invRev U++V).length (invRev (C++W)++X).length with h|h
  · have pre := List.prefix_of_prefix_length_le f₁ f₂ h
    have ov := double_read_zero hn (hb.inverse le_rfl) (ha.inverse le_rfl)
      (by simp only [FreeGroup.invRev_length];omega) fr (Sec72.fracPower_infix rev pre.isInfix)
    simp only [List.length_append,FreeGroup.invRev_length] at ov
    omega
  have pre := List.prefix_of_prefix_length_le f₂ f₁ h
  have ov := double_read_zero hn (hb.inverse le_rfl) (ha.inverse le_rfl)
    (by simp only [FreeGroup.invRev_length];omega) (Sec72.fracPower_infix fr pre.isInfix) rev
  simp only [List.length_append,FreeGroup.invRev_length] at ov
  omega

theorem RecoveredZero.reject_distinct {c : ℕ} (h : RecoveredZero T A L i p c)
    (tr : Bridge213 T q Z R D W) (e : A = L++Z++R)
    (hn : 1 ≤ n) (hb : Selection.Root T k b) (per : b.length=p) (lt : p ≠ q) (strong : p ≤ W.length+q)
    (split : L = P++X) (lp : P.length=i)
    (fr : FracPower b (X++D++W)) (xl : 2*p ≤ X.length)
    (low : 22*p+c ≤ 2*(D.length+W.length) ∨ (q < p ∧ 20*p+c ≤ 2*(D.length+W.length))) (up : D.length+W.length ≤ 21*p)
    : False := by
  obtain ⟨F,H,R',B,M,C,J,a,eq,st,re,sm,large,ha,pa,⟨K,hk⟩,can,cl,V,vf,lv,frv⟩ := h
  have full := eq.symm.trans e
  have preL : L <+: F++H++R' := ⟨Z++R,by rw [full,List.append_assoc]⟩
  obtain ⟨δ,v⟩ := List.prefix_of_prefix_length_le preL (List.prefix_append _ _) re
  have len := congrArg List.length v
  rw [List.length_append] at len
  have vr : δ++R' = Z++R := by
    apply List.append_cancel_left (as:=L)
    rw [← List.append_assoc,v,full,List.append_assoc]
  obtain ⟨I,fi⟩ := List.prefix_of_prefix_length_le
    (show F <+: F++H++R' from ⟨H++R',by rw [List.append_assoc]⟩)
    ((show P <+: L from ⟨X,split.symm⟩).trans preL) (by omega)
  have hH : H = I++X++δ := by
    rw [split,← fi] at v
    apply List.append_cancel_left (as:=F)
    simpa only [List.append_assoc] using v.symm
  have base : I++X++(δ++B++M++K) = (List.replicate n a).flatten := by
    rw [hH] at hk
    simpa only [List.append_assoc] using hk
  obtain ⟨N,_,sub,_⟩ := align_for_deep hn ha hb base (by omega) (by omega)
    (show FracPower b ([]++X++(D++W)) by rwa [List.nil_append,← List.append_assoc])
  have s : D++W <+: δ++B++M := List.prefix_of_prefix_length_le sub
    ((List.prefix_append _ K).trans (List.prefix_append _ _))
    (by simp only [List.length_append];omega)

  obtain ⟨U,vU⟩ := List.prefix_of_prefix_length_le (List.prefix_append (δ++B) M)
    s (by simp only [List.length_append];omega)
  obtain ⟨Y,y⟩ := s
  rw [← vU,List.append_assoc] at y
  have my := List.append_cancel_left y
  have alt : C++invRev Y++invRev U++J ∈ T.Can k := by
    rw [← my,FreeGroup.invRev_append] at can
    simpa only [List.append_assoc] using can
  have lenU := congrArg List.length vU
  simp only [List.length_append] at lenU
  rw [← my,FreeGroup.invRev_append] at frv
  have pow := Sec72.fracPower_infix frv (show invRev U++V <:+ invRev Y++invRev U++V
    from ⟨invRev Y,by rw [List.append_assoc]⟩).isInfix
  apply tr.reject_zero hn ha (by omega) (by omega) vU.symm (by omega) alt _ vf (by omega) pow
  unfold oldClass at *
  rw [← vr,Tower.cls_append,Tower.cls_append,mul_assoc,cl]

theorem RecoveredZero.reject_zero {c : ℕ} (h : RecoveredZero T A L i p c)
    (tr : Bridge213 T q Z R D W) (e : A = L++Z++R)
    (hn : 1 ≤ n) (hb : Selection.Root T k b) (per : b.length=p) (lt : p < q)
    (split : L = P++X) (lp : P.length=i)
    (fr : FracPower b (X++D++W)) (xl : 2*p ≤ X.length)
    (low : 22*p+c ≤ 2*(D.length+W.length) ∨ (q < p ∧ 20*p+c ≤ 2*(D.length+W.length))) (up : D.length+W.length ≤ 21*p)
    : False := by
  exact h.reject_distinct tr e hn hb per lt.ne (by omega) split lp fr xl low up

end Burnside253.Paths.WindowTurn

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k i t q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A L P Q Z R X W D E : Wd m} {I : Span}
    {F : Roots (Fin m × Bool)}

end Burnside253.Paths.WindowTurn
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k i q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A L P Q Z R X W D E : Wd m} {I : Span}
    {F : Roots (Fin m × Bool)}


theorem OneGuard.reject229 {J U : Wd m}
    (guard : OneGuard (nextRoots T hn) L W q) {b : Wd m} (hb : b ∈ (nextRoots T hn).set) (eq : b.length = q)
    {z : ℕ} (read : Reads (L++W++E) (lineOf b hb.prim z) J.length (J.length+U.length))
    (full : J <+: L++W++E)
    (long : q < W.length) (before : J.length+10*q ≤ L.length)
    (after : L.length+q ≤ J.length+U.length)
    (word : ∃ a ∈ (nextRoots T hn).set, a.length = q ∧ FracPower a W) : False := by
  obtain ⟨X,h⟩ := List.prefix_of_prefix_length_le full
    (show L <+: L++W++E from ⟨W++E,by rw [List.append_assoc]⟩) (by omega)
  obtain ⟨a,ha,per,frac⟩ := word
  obtain ⟨r,rd⟩ := (frac_iff ha.prim L W E).mp frac
  have mt := read.common rd (show J.length ≤ L.length by omega) le_rfl
    after (by omega)
  have same := eq_of_one mt (show b.length = a.length by omega)
    (show b.length ≤ L.length+q-L.length by omega)
  rw [← same] at rd
  have fr : FracPower b (X++W) := by
    refine (frac_iff hb.prim J _ E).mpr ⟨z,?_⟩
    rw [← List.append_assoc,h,List.length_append,← Nat.add_assoc,← List.length_append,h]
    refine ⟨by omega,rd.bound,?_⟩
    intro i lo hi
    by_cases le : L.length ≤ i
    · exact rd.at_pos i le hi
    · exact read.at_pos i lo (by omega)
  have short := guard long b hb eq X ⟨_,h⟩ fr
  rw [← h,List.length_append] at before
  omega

end Burnside253.Paths.WindowTurn

/-! The long part of a newly created arm has a smaller neighbour on the left,
and can pay for its excess by the unchanged correction to its left end. -/
end
