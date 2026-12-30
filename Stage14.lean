module
public import Stage03
public import Stage04
public import Stage06
public import Stage08
public import Stage09
public import Stage11
public import Stage12
public import Stage13

@[expose] public section

-- Burnside253/PadInterval
section
-- SPDX-License-Identifier: GPL-3.0-only


/-!
Two one-period cuts determine the intervening text. Insert ten
periods at the left edge of the first bar and ten at the right
edge of the second bar. Both old-rank powers are visible even
if the original cuts appear in the opposite order.
-/
namespace Burnside253.Paths.Track.Bridge
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Span Bar)
open Burnside253.Step (withRoots)

variable {m n k p q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {I J I' J' : Span} {X Y L R W V a b c d U P Q H P' Q' : Wd m}
local notation "cv" => T.toTower.cls k

private theorem slide {F : Roots (Fin m × Bool)} (bar : Bar F X p I)
    (h : X = L++ten c++U) (len : c.length = p) (st : L.length = I.start)
    (e : X = L++H++a++R) (per : a.length = p)
    (room : L.length+H.length+p ≤ I.stop) :
    ten c ++ H = H ++ ten a := by
  obtain ⟨big,x,_,px,run⟩ := bar
  have pos := x.pos
  have stream (i : ℕ) : some (x.letter (L.length+i)) = pw c i := by
    have j := Nat.mod_lt i (show 0<p by omega)
    have idx : i%p < c.length := by omega
    have at0 : x.letter (L.length+(i%p)) = x.letter (L.length+i) := by
      have step := periodic_add_mul x.periodic (L.length+i%p) (i/p)
      rw [px,Nat.add_assoc,Nat.mod_add_div'] at step
      exact step.symm
    have pre : c <+: ten c := by
      have z := S41.pow_prefix_pow c (by decide : 1 ≤ 10)
      rw [S41.pow_one] at z
      exact z
    obtain ⟨D,hD⟩ := pre
    have ext : X = L++c++(D++U) := by rw [h,←hD];simp only [List.append_assoc]
    rw [←at0,←run.at_pos _ (by omega) (by unfold Span.stop;omega),ext,at_middle L c (D++U) idx,pw,len]
  have pref : H <+: (List.replicate H.length c).flatten := by
    apply prefix_pow_of_letters (by omega)
    intro i hi
    rw [←stream,←run.at_pos _ (by omega) (by omega),e,List.append_assoc (L++H),
      at_middle L H (a++R) hi]
  have rot : a = c.rotate H.length := by
    apply List.ext_getElem (by rw [List.length_rotate,per,len])
    intro i h1 h2
    apply Option.some.inj
    have y := stream (H.length+i)
    rw [←run.at_pos _ (by omega) (by omega),e,← Nat.add_assoc,← List.length_append,at_middle (L++H) a R h1,Nat.add_comm H.length i,←Sec72.pw_rotate] at y
    rw [←List.getElem?_eq_getElem h2,←List.getElem?_eq_getElem h1,y,pw,Nat.mod_eq_of_lt h2]
  rw [rot]
  exact (append_rotate_pow (by omega) pref 10).symm

private theorem front (bar : Bar (nextRoots T hn) X p I)
    (cut : X = P++a++R) (per : a.length = p)
    (lo : I.start ≤ P.length) (up : P.length+p ≤ I.stop) :
    ∃ L c V H, Selection.Root T k c ∧ c.length=p ∧ L.length=I.start ∧
      X = L++ten c++V ∧ P=L++H ∧ ten c++H=H++ten a := by
  have size := bar.1
  obtain ⟨L,c,V,rt,len,st,e⟩ := block bar (d:=0) (e:=0) (by omega)
  rw [Nat.add_zero] at st
  have hl : L <+: X := (Pair.Cut.prefix (B:=ten c) ⟨V,e⟩)
  have hp : P <+: X := (Pair.Cut.prefix (B:=a) ⟨R,cut⟩)
  obtain ⟨H,hH⟩ := List.prefix_of_prefix_length_le hl hp (by omega)
  subst P
  exact ⟨L,c,V,H,rt,len,st,e,rfl,slide bar e len st cut per
    (by rw [List.length_append] at up;omega)⟩

private theorem insertPow (can : X ∈ T.Can k) (e : X = L++ten c++U) (rt : Selection.Root T k c) :
    L++ten c++ten c++U ∈ T.Can k := by
  rw [e] at can
  have h := T.pow_mem_can le_rfl rt.prim rt.red rt.fresh can (N:=10+10) (by decide)
  rw [flatten_replicate_add,←List.append_assoc L] at h
  exact h

theorem add_front (can : X ∈ T.Can k) (bar : Bar (nextRoots T hn) X p I)
    (cut : X = P++a++R) (per : a.length = p)
    (lo : I.start ≤ P.length) (up : P.length+p ≤ I.stop) :
    P++ten a++a++R ∈ T.Can k := by
  obtain ⟨L,c,V,H,rt,_,_,e,rfl,slide⟩ := front bar cut per lo up
  have z := insertPow can e rt
  have tail : H++a++R = ten c++V := List.append_cancel_left (as:=L)
    (by simpa only [List.append_assoc] using cut.symm.trans e)
  rw [List.append_assoc (L++ten c),← tail] at z
  rw [List.append_assoc L H (ten a),←slide]
  simpa only [List.append_assoc] using z


private theorem add_back (can : X ∈ T.Can k) (bar : Bar (nextRoots T hn) X q J)
    (cut : X = Q++b++R) (per : b.length = q)
    (lo : J.start ≤ Q.length) (up : Q.length+q ≤ J.stop) :
    ∃ Y, Y ∈ T.Can k ∧ Pair.Cut Y (ten b) Q ∧
      ∀ Z : Wd m, Z <+: X → Z.length ≤ J.stop → Z <+: Y := by
  have back := bar.mirror (D:=withRoots T) rfl
  have e : invRev X = invRev R ++ invRev b ++ invRev Q := by
    rw [cut,FreeGroup.invRev_append,FreeGroup.invRev_append,List.append_assoc]
  have per' : (invRev b).length = q := by rw [FreeGroup.invRev_length,per]
  have lo' : (J.reflect X.length).start ≤ (invRev R).length := by
    simp only [Span.reflect,cut,List.length_append,FreeGroup.invRev_length];omega
  have up' : (invRev R).length+q ≤ (J.reflect X.length).stop := by
    rw [Span.end_refl bar.bound,FreeGroup.invRev_length,cut,List.length_append,List.length_append];omega
  have can' := T.invRev_mem_can le_rfl (add_front (T.invRev_mem_can le_rfl can) back e per' lo' up')
  simp only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,ten,S41.invRev_pow,List.append_assoc] at can'
  have commute : b ++ ten b = ten b ++ b := by
    unfold ten
    rw [←S71d.pow_succ_eq,←S71d.pow_succ_eq']
  refine ⟨Q++b++ten b++R,by simpa only [ten,List.append_assoc] using can',⟨b++R,?_⟩,?_⟩
  · rw [List.append_assoc Q b,commute]; simp only [List.append_assoc]
  intro Z pre length
  obtain ⟨L,c,V,H,rt,_,st,_,pl,slide⟩ := front back e per' lo' up'
  have R' : R = invRev H ++ invRev L := by
    simpa only [FreeGroup.invRev_invRev,FreeGroup.invRev_append] using congrArg invRev pl
  have rot : ten b ++ invRev H = invRev H ++ ten (invRev c) := by
    simpa only [FreeGroup.invRev_invRev,FreeGroup.invRev_append,ten,S41.invRev_pow] using
      congrArg invRev slide.symm
  have len : (Q++b++invRev H).length = J.stop := by
    have bound := bar.bound
    rw [cut,R',List.length_append,List.length_append,List.length_append,
      FreeGroup.invRev_length,FreeGroup.invRev_length] at bound
    simp only [Span.reflect,cut,R',List.length_append,FreeGroup.invRev_length] at st ⊢
    omega
  have first : Q++b++invRev H <+: X := ⟨invRev L,by rw [cut,R',List.append_assoc]⟩
  apply (List.prefix_of_prefix_length_le pre first (by omega)).trans
  exact ⟨ten (invRev c)++invRev L,by
    rw [R',←List.append_assoc (Q++b++ten b),List.append_assoc (Q++b) (ten b),rot]
    simp only [List.append_assoc]⟩

private theorem pad (can : X ∈ T.Can k)
    (left : Bar (nextRoots T hn) X p I) (right : Bar (nextRoots T hn) X q J)
    (ord : I.start < J.start) (h : Pair.Cut X a P) (f : Pair.Cut X b Q)
    (per : a.length = p) (per' : b.length = q)
    (lo : I.start ≤ P.length) (up : P.length+p ≤ I.stop)
    (lo' : J.start ≤ Q.length) (up' : Q.length+q ≤ J.stop) :
    ∃ Y Q', Y ∈ T.Can k ∧ Pair.Cut Y (ten a) P ∧ Pair.Cut Y (ten b) Q' ∧
      Q'.length = Q.length+10*p ∧ cv Q' = cv P * cv (ten a) * (cv P)⁻¹ * cv Q ∧
      ∀ H : Wd m, Q=P++H → Q'=P++ten a++H := by
  obtain ⟨S,ex⟩ := h
  obtain ⟨R,ex'⟩ := f
  obtain ⟨L,c,V,H,rt,len,st,init,rfl,slide⟩ := front left ex per lo up
  obtain ⟨Y,hY,⟨Y',ey⟩,keep⟩ := add_back can right ex' per' lo' up'
  have first : L++ten c <+: X := ⟨V,init.symm⟩
  have upto : L++H <+: X := ⟨a++S,by simp only [ex,List.append_assoc]⟩
  have size := left.1
  have bound := left.order right ord
  obtain ⟨D,hD⟩ := keep _ first (by rw [List.length_append,ten,length_flatten_replicate,len]; unfold Span.stop at bound ⊢;omega)
  obtain ⟨E,hE⟩ := keep _ upto (by omega)
  obtain ⟨G,hG⟩ := List.prefix_of_prefix_length_le
    (show L <+: X from (List.prefix_append L (ten c)).trans first)
    (show Q <+: X from Pair.Cut.prefix (B:=b) ⟨R,ex'⟩) (by omega)
  subst Q
  have tail : ten c++D = H++E := List.append_cancel_left (as:=L)
    (by simpa only [List.append_assoc] using hD.trans hE.symm)
  have other : ten c++D = G++ten b++Y' := List.append_cancel_left (as:=L)
    (by simpa only [List.append_assoc] using hD.trans ey)
  refine ⟨L++ten c++ten c++D,L++ten c++G,insertPow hY hD.symm rt,
    ⟨E,?_⟩,⟨Y',?_⟩,?_,?_,?_⟩
  · rw [List.append_assoc (L++ten c),tail,← List.append_assoc,
      List.append_assoc L (ten c),slide]
    simp only [List.append_assoc]
  · rw [List.append_assoc (L++ten c),other];simp only [List.append_assoc]
  · simp only [List.length_append,ten,length_flatten_replicate,len];omega
  · have step : cv (ten c) * cv H = cv H * cv (ten a) := by
      simpa only [Tower.cls_append] using congrArg cv slide
    simp only [Tower.cls_append]
    rw [mul_assoc (cv L) (cv H),←step]
    group
  · intro K e
    rw [List.append_assoc L] at e
    rw [List.append_cancel_left e,←List.append_assoc,List.append_assoc L (ten c),slide]
    simp only [List.append_assoc]


private theorem gatePow (rt : Selection.Root T k a) : Pair.Gate (T.Can k) (ten a) :=
  Pair.gate_of_fresh (T:=T.toTower) T.ih11 le_rfl rt.prim rt.red rt.fresh

theorem one_prefix (can : X ∈ T.Can k) (can' : Y ∈ T.Can k)
    (left : Bar (nextRoots T hn) X p I) (left' : Bar (nextRoots T hn) Y p I')
    (rt : Selection.Root T k a) (per : a.length=p)
    (h : Pair.Cut X a P) (h' : Pair.Cut Y a P')
    (lo : I.start ≤ P.length) (up : P.length+p ≤ I.stop)
    (lo' : I'.start ≤ P'.length) (up' : P'.length+p ≤ I'.stop)
    (cls : cv P = cv P') : P=P' := by
  obtain ⟨L,u⟩ := h
  obtain ⟨R,v⟩ := h'
  have x := add_front can left u per lo up
  have y := add_front can' left' v per lo' up'
  rw [List.append_assoc (P++ten a)] at x
  rw [List.append_assoc (P'++ten a)] at y
  exact (gatePow rt).left_eq (T:=T.toTower) le_rfl x y cls

theorem one_segment (u : X ∈ T.Can k) (v : Y ∈ T.Can k)
    (ga : Selection.Root T k a) (gb : Selection.Root T k b)
    (pu : Pair.Cut X a P) (pv : Pair.Cut Y a P')
    (qu : Pair.Cut X b Q) (qv : Pair.Cut Y b Q')
    {z : FreeGroup (Fin m) ⧸ T.toTower.N k}
    (pl : cv P' = z*cv P) (ql : cv Q' = z*cv Q)
    (l : Bar (nextRoots T hn) X p I) (l' : Bar (nextRoots T hn) Y p I')
    (r : Bar (nextRoots T hn) X q J) (r' : Bar (nextRoots T hn) Y q J')
    (ord : I.start < J.start) (ord' : I'.start < J'.start)
    (lu : I.start ≤ P.length) (lu' : P.length+p ≤ I.stop)
    (lv : I'.start ≤ P'.length) (lv' : P'.length+p ≤ I'.stop)
    (ru : J.start ≤ Q.length) (ru' : Q.length+q ≤ J.stop)
    (rv : J'.start ≤ Q'.length) (rv' : Q'.length+q ≤ J'.stop)
    (len : a.length=p) (len' : b.length=q) :
    P.length+Q'.length = P'.length+Q.length ∧
      (P.length ≤ Q.length → ∃ H : Wd m, Q=P++H ∧ Q'=P'++H) := by
  obtain ⟨A,U,ha,lx,rx,luq,cu,jx⟩ := pad u l r ord pu qu len len' lu lu' ru ru'
  obtain ⟨B,V,hb,ly,ry,lvq,cv',jy⟩ := pad v l' r' ord' pv qv len len' lv lv' rv rv'
  have right := (ends l' r' ord').1
  have val : cv V = z * cv U := by rw [cv',cu,pl,ql];group
  obtain ⟨H,eq,eq'⟩ := (gatePow ga).interval (gatePow gb) ha hb lx rx ly ry (by omega) pl val
  have a1 := congrArg List.length eq
  have a2 := congrArg List.length eq'
  rw [List.length_append] at a1 a2
  refine ⟨by omega,?_⟩
  intro le
  obtain ⟨M,hM⟩ := List.prefix_of_prefix_length_le pu.prefix qu.prefix le
  obtain ⟨N,hN⟩ := List.prefix_of_prefix_length_le pv.prefix qv.prefix (by omega)
  have s := eq.symm.trans (jx M hM.symm)
  have t := eq'.symm.trans (jy N hN.symm)
  rw [List.append_assoc P (ten a)] at s
  rw [List.append_assoc P' (ten a)] at t
  have same := (List.append_cancel_left s).symm.trans (List.append_cancel_left t)
  rw [List.append_cancel_left same] at hM
  exact ⟨N,hM.symm,hN.symm⟩

/-- The distances from the first gate to its right endpoint and from
the second gate to its left endpoint are preserved simultaneously. -/
theorem one_align {J L R : Span} {A B : Wd m} (u : U ∈ T.Can k) (v : V ∈ T.Can k)
    (ga : Selection.Root T k A) (gb : Selection.Root T k B)
    (pu : Pair.Cut U A P) (pv : Pair.Cut V A P')
    (qu : Pair.Cut U B Q) (qv : Pair.Cut V B Q')
    {z : FreeGroup (Fin m) ⧸ T.toTower.N k}
    (pl : cv P' = z*cv P) (ql : cv Q' = z*cv Q)
    (l : Bar (nextRoots T hn) U p I) (l' : Bar (nextRoots T hn) V p J) (r : Bar (nextRoots T hn) U q L) (r' : Bar (nextRoots T hn) V q R)
    (ord : I.start < L.start) (ord' : J.start < R.start)
    (lu : I.start ≤ P.length) (lu' : P.length+p ≤ I.stop)
    (lv : J.start ≤ P'.length) (lv' : P'.length+p ≤ J.stop)
    (ru : L.start ≤ Q.length) (ru' : Q.length+q ≤ L.stop)
    (rv : R.start ≤ Q'.length) (rv' : Q'.length+q ≤ R.stop)
    (len : A.length=p) (len' : B.length=q) :
    I.stop-P.length=J.stop-P'.length ∧ Q.length-L.start=Q'.length-R.start := by
  obtain ⟨eq,seg⟩ := one_segment u v ga gb pu pv qu qv pl ql l l' r r' ord ord'
    lu lu' lv lv' ru ru' rv rv' len len'
  have copy : ∀ i j : ℕ, i+P'.length=j+P.length → P.length ≤ i → i < Q.length →
      U[i]? = V[j]? := by
    intro i j e lo up
    obtain ⟨H,h,h'⟩ := seg (by omega)
    obtain ⟨X,ux⟩ := qu
    obtain ⟨Y,vy⟩ := qv
    subst Q Q'
    rw [ux,vy,List.append_assoc P H,List.append_assoc P' H,
      show i=P.length+(i-P.length) by omega,show j=P'.length+(i-P.length) by omega,
      at_middle _ _ _ (by simp only [List.length_append] at up ⊢;omega),
      at_middle _ _ _ (by simp only [List.length_append] at up ⊢;omega)]
  have a := anchor pu pv len.ge
  have b := anchor qu qv len'.ge
  have left : ∀ i j : ℕ, i+Q'.length=j+Q.length → L.start ≤ i+1 → R.start ≤ j+1 →
      i < Q.length → U[i]? = V[j]? := by
    intro i j same low low' hi
    by_cases le : P.length ≤ i
    · exact copy i j (by omega) le hi
    exact a.inside l l' lu lu' lv lv' (by omega) (by omega) (by omega) (by omega) (by omega)
  have endL := l.order r ord
  have endR := l'.order r' ord'
  have right : ∀ i j : ℕ, i+P'.length=j+P.length → i ≤ I.stop → j ≤ J.stop →
      P.length ≤ i → U[i]? = V[j]? := by
    intro i j same low low' hi
    by_cases le : i < Q.length
    · exact copy i j same hi le
    exact b.inside r r' ru ru' rv rv' (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨le_antisymm ?_ (a.stop_le l l' lu lu' lv lv' right),
    le_antisymm ?_ (b.start_le r r' ru ru' rv rv' left (by omega))⟩
  · apply a.symm.stop_le l' l lv lv' lu lu'
    intro i j h il jl hi
    exact (right j i (by omega) jl il (by omega)).symm
  · apply b.symm.start_le r' r rv rv' ru ru' _ (by omega)
    intro i j h il jl hi
    exact (left j i (by omega) jl il (by omega)).symm

end Burnside253.Paths.Track.Bridge
end

-- Burnside253/VertexWitness
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Ten copies in the output from translation of the bits in the input.
There are no new-rank hypotheses on products, prefixes or splicing. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open FreeGroup (invRev)
open Descending (State)
variable {m n k N i j r q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {x : State} {O A B : Config m} {L a U : Wd m}
local notation "cv" => T.toTower.cls k

open BurnsideOdd.S72c
namespace Cube
variable (g : Cube T D hn N p O)

def edits (x : State) (j : ℕ) : Wd m :=
  (g.v x).w ++ invRev (g.v (fromIndex x j)).w

theorem edits_old (x : State) (j : ℕ) :
    cv (g.edits x j) = g.corr x j := by
  rw [edits,T.toTower.cls_append,T.toTower.cls_invRev]; rfl

theorem edits_new (x : State) (j : ℕ) :
    (setData T D).toTower.cls (k+1) (g.edits x j) = 1 := by
  let Z := (setData T D).toTower
  change Z.cls (k+1) _ = 1
  rw [edits,Z.cls_append,Z.cls_invRev]
  apply mul_inv_eq_one.mpr
  exact ((g.reach _).value g.rules.selected).trans ((g.reach _).value g.rules.selected).symm

end Cube
namespace Repeat
variable (h : Repeat N O p x i r L a)
include h

theorem cuts (g : Cube T D hn N p O) :
    ∃ b F H, Selection.Root T k b ∧
      Conj (relN (setData T D).Rel (k+1)) a F ∧ ∀ j : ℕ, j ≤ 10 →
      ∃ Q, Pair.Cut (g.v x).w b Q ∧ cv Q = cv F ^ j * cv H ∧
        Square.Bar (nextRoots T hn) (g.v x).w b.length ((g.v x).s (i+j*r)) ∧
        ((g.v x).s (i+j*r)).start ≤ Q.length ∧
        Q.length + b.length ≤ ((g.v x).s (i+j*r)).stop := by
  let Z := (setData T D).toTower
  let b := signedRoot (O.phase p i) (x i)
  let F := g.edits x (i+r) ++ (L++a++invRev L) ++ invRev (g.edits x i)
  let H := g.edits x i ++ O.pre i ++ offset (O.phase p i) (x i)
  refine ⟨b,F,H,g.signed_root (h.valid le_rfl (by omega)) _,?_,?_⟩
  · refine conj_of_quot (FreeGroup.mk L) ?_
    change Z.cls (k+1) F = Z.cls (k+1) L * Z.cls (k+1) a * (Z.cls (k+1) L)⁻¹
    have e (l) : Z.cls (k+1) (g.edits x l) = 1 := g.edits_new x l
    simp only [F,Z.cls_append,Z.cls_invRev,e,inv_one,one_mul,mul_one]
  intro j hj
  have le := Nat.add_le_add_left (Nat.mul_le_mul_right r hj) i
  have on := h.valid (Nat.le_add_right _ _) le
  obtain ⟨Q,cut,lo,up,eq⟩ := g.retained11 x on
  obtain ⟨ph,bit⟩ := h.same T j hj
  rw [ph,bit] at cut eq
  have len : b.length = p (i+j*r) := by
    unfold b signedRoot
    rw [←ph]
    split <;> simp only [FreeGroup.invRev_length,g.phase_length on]
  refine ⟨Q,cut,?_,by rw [len]; exact (g.valid x).bar _ on,lo,by rw [len];exact up⟩
  have f : cv F = g.corr x (i+r) * cv (L++a++invRev L) * (g.corr x i)⁻¹ := by
    unfold F
    rw [T.toTower.cls_append,T.toTower.cls_append,
      T.toTower.cls_invRev,g.edits_old,g.edits_old]
  rw [eq,h.displace g j hj,f,mul_assoc]
  unfold H
  simp only [T.toTower.cls_append,g.edits_old]

/-- Recover a literal tenth power. No labels on the edited prefixes and
no upper bounds on their drift are assumed. -/
theorem recover (g : Cube T D hn N p O) :
    ∃ Y, Conj (relN (setData T D).Rel (k+1)) a Y ∧
      (ten Y <:+: (g.v x).w ∨ ten Y <:+: invRev (g.v x).w) := by
  obtain ⟨b,F,H,hb,con,cuts⟩ := h.cuts g
  obtain ⟨P,z,p₀,bp,lp,rp⟩ := cuts 0 (by decide)
  obtain ⟨Q,s,p₁,bq,lq,rq⟩ := cuts 1 (by decide)
  rw [pow_zero,one_mul] at p₀
  rw [pow_one] at p₁
  have ord (j : ℕ) (hj : j+1 ≤ 10) :
      ((g.v x).s (i+j*r)).start < ((g.v x).s (i+(j+1)*r)).start := by
    have gap := h.gap
    have hi := Nat.add_le_add_left (Nat.mul_le_mul_right r hj) i
    rw [Nat.succ_mul] at hi ⊢
    exact (g.valid x).lt _ _ (h.valid (by omega) (by omega)) (h.valid (by omega) hi) (by omega)
  have before : P.length ≤ Q.length := by
    have edge := ord 0 (by decide)
    have stop := bp.order bq edge
    obtain ⟨_,x,cx,px,hx⟩ := bp
    obtain ⟨_,y,cy,py,hy⟩ := bq
    have := (hx.ordered_overlap hy cx cy edge stop).2.2.2 (px.trans py.symm)
    omega
  obtain ⟨Y,hY⟩ := List.prefix_of_prefix_length_le z.prefix s.prefix before
  have steps (j : ℕ) (hj : j ≤ 10) :
      ∃ W, Pair.Cut (g.v x).w b W ∧ cv W = cv F ^ j * cv H ∧
        Square.Bar (nextRoots T hn) (g.v x).w b.length ((g.v x).s (i+j*r)) ∧
        ((g.v x).s (i+j*r)).start ≤ W.length ∧
        W.length + b.length ≤ ((g.v x).s (i+j*r)).stop ∧
        W=P++(List.replicate j Y).flatten := by
    induction j with
    | zero => exact ⟨P,z,by rw [pow_zero,one_mul,p₀],bp,lp,rp,by simp⟩
    | succ j ih =>
      obtain ⟨W,cw,ew,bw,lw,rw,step⟩ := ih (by omega)
      obtain ⟨U,cu,eu,bu,lu,ru⟩ := cuts (j+1) hj
      have pl : cv W = cv F^j * cv P := by rw [ew,p₀]
      have ql : cv U = cv F^j * cv Q := by rw [eu,p₁,pow_succ,mul_assoc]
      obtain ⟨K,eK,fK⟩ := (Bridge.one_segment (g.valid x).can (g.valid x).can
        hb hb z cw s cu pl ql bp bw bq bu (ord 0 (by decide)) (ord j hj)
        lp rp lw rw lq rq lu ru rfl rfl).2 before
      have same := List.append_cancel_left (eK.symm.trans hY.symm)
      refine ⟨U,cu,eu,bu,lu,ru,?_⟩
      rw [fK,step,same,Sec72.flatten_replicate_succ,List.append_assoc]
  obtain ⟨V,t,_,_,_,_,vt⟩ := steps 10 le_rfl
  have sub : ten Y <:+: (g.v x).w ∨ ten Y <:+: invRev (g.v x).w := by
    rw [vt] at t
    exact .inl (List.infix_append_right.trans t.prefix.isInfix)
  let W := invRev H ++ F ++ H
  have ey : cv Y = cv W := by
    have c := congrArg cv hY
    rw [Tower.cls_append,p₀,p₁] at c
    unfold W
    rw [Tower.cls_append,Tower.cls_append,Tower.cls_invRev, mul_assoc,← c, inv_mul_cancel_left]
  refine ⟨Y,conj_trans con (conj_of_quot (FreeGroup.mk H)⁻¹ ?_),sub⟩
  let Z := (setData T D).toTower
  have lift : Z.cls (k+1) Y = Z.cls (k+1) W :=
    QuotientGroup.eq.mpr (old_subgroup T D (QuotientGroup.eq.mp ey))
  rw [map_inv,inv_inv]
  change Z.cls (k+1) Y = (Z.cls (k+1) H)⁻¹ * Z.cls (k+1) F * Z.cls (k+1) H
  rw [lift]
  unfold W
  rw [Z.cls_append,Z.cls_append,Z.cls_invRev]

theorem witness (g : Cube T D hn N p O) (can : (g.v x).w ∈ D.Can)
    (inv : ∀ X, X ∈ D.Can → invRev X ∈ D.Can) :
    Inside.Witness (setData T D).toTower (k+1) a := by
  obtain ⟨Y,cy,sub⟩ := h.recover g
  have m' {X} (hX : X ∈ D.Can) : X ∈ (setData T D).toTower.Can (k+1) := by
    rw [setData_Can_succ];exact hX
  rcases sub with s|s
  · exact ⟨Y,_,cy,m' can,s⟩
  · exact ⟨Y,_,cy,m' (inv _ can),s⟩
end Repeat
end Burnside253.Paths.Track
end

-- Burnside253/VertexLink
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A transported cut in each of three neighbouring marks identifies
the width in the middle, even for configurations from different words. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Descending (State)
open Square (Span Bar)
variable {m n k N N' i i' j j' b b' : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D D' : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ} {x y : State}
    {O O' A B : Config m} {F : Roots (Fin m × Bool)}
local notation "cv" => T.toTower.cls k
local notation "G" => FreeGroup (Fin m) ⧸ T.toTower.N k

def Linked (T : TowerFull m n 10 0 (k : ℕ∞)) (A B : Config m) (i j d : ℕ)
    (z : FreeGroup (Fin m) ⧸ T.toTower.N k) : Prop :=
  ∃ a P Q, Selection.Root T k a ∧ a.length = d ∧
    Pair.Cut A.w a P ∧ Pair.Cut B.w a Q ∧ T.toTower.cls k Q = z*T.toTower.cls k P ∧
    (A.s i).start ≤ P.length ∧ P.length+d ≤ (A.s i).stop ∧
    (B.s j).start ≤ Q.length ∧ Q.length+d ≤ (B.s j).stop

theorem eq_middle (u : Ordered (nextRoots T hn) N p A) (v : Ordered (nextRoots T hn) N' p' B)
    (can : A.w ∈ T.Can k) (can' : B.w ∈ T.Can k)
    (li : On N i) (lj : On N j) (lb : On N b) (il : i < j) (ir : j < b)
    (li' : On N' i') (lj' : On N' j') (lb' : On N' b') (il' : i' < j') (ir' : j' < b')
    (pi : p i = p' i') (pj : p j = p' j') (pb : p b = p' b')
    {z : G}
    (lc : Linked T A B i i' (p i) z) (mc : Linked T A B j j' (p j) z)
    (rc : Linked T A B b b' (p b) z) :
    (A.s j).width = (B.s j').width := by
  have vl := v.bar i' li'
  have vs := v.bar j' lj'
  have vr := v.bar b' lb'
  rw [← pi] at vl
  rw [← pj] at vs
  rw [← pb] at vr
  obtain ⟨L,P,P',a,ha,pu,pv,pl,sp,ep,sp',ep'⟩ := lc
  obtain ⟨M,Q,Q',d,hd,qu,qv,ql,sq,eq,sq',eq'⟩ := mc
  obtain ⟨R,H,H',c,hc,ru,rv,rl,sh,eh,sh',eh'⟩ := rc
  have first := (Bridge.one_align can can' a d pu pv qu qv pl ql (u.bar _ li) vl (u.bar _ lj) vs
    (u.lt _ _ li lj il) (v.lt _ _ li' lj' il')
    sp (by omega) sp' (by omega) sq (by omega) sq' (by omega) (by omega) (by omega)).2
  have last := (Bridge.one_align can can' d c qu qv ru rv ql rl (u.bar _ lj) vs (u.bar _ lb) vr
    (u.lt _ _ lj lb ir) (v.lt _ _ lj' lb' ir')
    sq (by omega) sq' (by omega) sh (by omega) sh' (by omega) (by omega) (by omega)).1
  unfold Span.stop at eq eq' last
  omega

theorem gate11 {a : Wd m} (root : Selection.Root T k a) :
    Pair.Gate (T.Can k) (eleven a) := by
  have h : Pair.Gate (T.Can k) (ten a) :=
    Pair.gate_of_fresh (T:=T.toTower) T.ih11 le_rfl root.prim root.red root.fresh
  obtain ⟨W,hw⟩ := S41.pow_prefix_pow a (by decide : 10 ≤ 11)
  unfold eleven
  rw [← hw]
  simpa only [ten,List.nil_append] using h.extend [] W

namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D' hn N' p' O')

theorem link (hi : On N i) (hi' : On N' i')
    (eq : O.phase p i = O'.phase p' i') (bit : x i = y i')
    {z : G} (e : cv (O'.pre i') = z*cv (O.pre i)) :
    Linked T (g.v x) (f.v y) i i' (p i) (f.corr y i'*z*(g.corr x i)⁻¹) := by
  obtain ⟨P,cu,lu,ru,pu⟩ := g.retained11 x hi
  obtain ⟨Q,cv',lv,rv,pv⟩ := f.retained11 y hi'
  have per := g.phase_length hi
  have pe : p' i' = p i := by rw [← f.phase_length hi',← eq,per]
  rw [pe] at rv
  rw [← eq,← bit] at cv' pv
  refine ⟨_,P,Q,g.signed_root hi (x i),?_,cu,cv',?_,lu,ru,lv,rv⟩
  · unfold signedRoot
    split <;> simp only [FreeGroup.invRev_length,per]
  · rw [pv,pu,e]
    group

/-- The multiplier of the cut is the same one site later, provided
that the unedited prefixes transform together and the local bits agree. -/
theorem link_step (hi : On N i) (hi' : On N' i')
    (eq : O.phase p i = O'.phase p' i') (bit : x i = y i')
    {z : G} (e : cv (O'.pre i') = z*cv (O.pre i)) :
    f.corr y (i'+1)*z*(g.corr x (i+1))⁻¹ = f.corr y i'*z*(g.corr x i)⁻¹ := by
  have tr : ((f.corr y i')⁻¹*f.corr y (i'+1))*z =
      z*((g.corr x i)⁻¹*g.corr x (i+1)) := by
    rw [f.corr_next y hi',g.corr_next x hi,e,← eq,← bit]
    exact jump_translate .. 
  calc
    _ = f.corr y i' * (((f.corr y i')⁻¹*f.corr y (i'+1))*z) *
          (g.corr x (i+1))⁻¹ := by group
    _ = _ := by rw [tr];group

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/TrackSheet
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! From ordered configurations to a sheet on an actual chain. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Config m} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)} {hn : 1 ≤ n}
open Descending (State Chain live site entry)
open Cube (patch)
variable {O : Config m} {g : Cube T D hn N p O} {Z : Chain}

structure Records (g : Cube T D hn N p O) (Z : Chain) : Prop where
  length : Z.length = N
  period : ∀ i, live Z i → (entry Z i).p = p i
  reading : ∀ i, live Z i → ∀ l b r,
    (entry Z i).F l b r = (g.w (patch i l b r) i : ℤ)

  tags : ∀ i, live Z i → ∀ l b r,
    (entry Z i).tag l b r = true ↔ g.mark (patch i l b r) i 85
  boost : ∀ i, live Z i → (entry Z i).bonus = decide (n = 191)

namespace Records
variable (h : Records g Z)
include h

theorem isOn : live Z i ↔ On N i := by unfold live On;rw [h.length]

theorem length_at (hi : live Z i) (x : State) :
    Sweep.len Z x i = (((g.v x).s i).width : ℤ) := by
  unfold Sweep.len
  change (entry Z i).F (x (i-1)) (x i) (x (i+1)) = (g.w x i : ℤ)
  rw [h.reading i hi,← g.reduce (h.isOn.mp hi)]

theorem ends (hi : live Z i) (d : Bool) (off : ¬ live Z (Descending.next i d)) :
    Descending.flat (site Z i d) := by
  intro a b
  rw [h.isOn] at off
  cases d
  · change (entry Z i).F false b a = (entry Z i).F true b a
    rw [h.reading _ hi,h.reading _ hi,Cube.w,Cube.w,g.flatL off]
  · change (entry Z i).F a b false = (entry Z i).F a b true
    rw [h.reading _ hi,h.reading _ hi,Cube.w,Cube.w,g.flatR off]

theorem edit (hi : live Z i) (d l b : Bool) :
    let t := site Z i d
    Neighbors T D hn t.p t.q (t.F l b false) (t.F l b true) := by
  by_cases hj : live Z (Descending.next i d)
  swap
  · exact .inl (h.ends hi d hj l b)
  have oi := h.isOn.mp hi
  have big := oi.1
  have oj := h.isOn.mp hj
  cases d
  · have e := (g.pair oj (patch i false b l)).near i oi (.inr (show i-1+1=i by omega))
    change On N (i-1) at oj
    simp only [Descending.next,Bool.false_eq_true,↓reduceIte,Cube.updL oi] at e
    simp only [site,Descending.next,Bool.false_eq_true,↓reduceIte] at hj ⊢
    rw [h.period i hi,h.period _ hj,h.reading i hi,h.reading i hi]
    exact e
  · have e := (g.pair oj (patch i l b false)).near i oi (.inl rfl)
    simp only [Descending.next,↓reduceIte,Cube.updR] at e
    simp only [site,Descending.next,↓reduceIte] at hj ⊢
    rw [h.period i hi,h.period _ hj,h.reading i hi,h.reading i hi]
    exact e

theorem sheet (lb : 229 ≤ n) (hw : Strip T D 84 O.w)
    (initial : Coverage (nextRoots T hn) N ∅ O) :
    Sheet T D Z (fun x => (g.v x).w) (fun x i => ((g.v x).s i).start) lb := by
  refine ⟨g.rules.selected,by rw [g.start];exact hw,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have low := (g.valid zero).reserve.low i (h.isOn.mp hi)
    simp only [active_zero,debt,Finset.notMem_empty,↓reduceIte,Nat.add_zero] at low
    rw [h.length_at hi]
    change 45 * ((entry Z i).p:ℤ) ≤ _
    rw [h.period i hi]
    exact_mod_cast low
  · intro x y a
    rw [g.agree (x:=x) (y:=y) (fun i hi => a i (h.isOn.mpr hi))]
  · intro x i hi
    obtain ⟨L,U,R,a,S,X,G,Y,t,c,e,a₁,a₂,s₁,s₂,w₁,w₂⟩ := (g.pair (h.isOn.mp hi) x).side
    exact ⟨L,U,R,a,S,X,G,Y,t,c,(h.period i hi).trans e,a₁,a₂,s₁,s₂,
      (h.length_at hi _).trans (congrArg Nat.cast w₁),
      (h.length_at hi _).trans (congrArg Nat.cast w₂)⟩
  · intro i hi d l b r r'
    cases r <;> cases r'
    · exact Or.inl rfl
    · exact h.edit hi d l b
    · exact (h.edit hi d l b).symm
    · exact Or.inl rfl
  · intro i hi;rw [h.boost _ hi];simp;omega
  · exact fun _ hi => h.ends hi
  · intro x i hi
    by_cases e : i = Z.length
    · rw [e]
    · have fin : live Z Z.length := ⟨hi.1.trans_le hi.2,le_rfl⟩
      exact ((g.valid x).lt _ _ (h.isOn.mp hi) (h.isOn.mp fin) (lt_of_le_of_ne hi.2 e)).le
  · intro x u hu lg
    obtain ⟨i,oi,e,per⟩ := ((g.reach x).coverage g.rules.selected initial).final
      (g.valid x).toOrdered u hu lg
    have hi := h.isOn.mpr oi
    exact ⟨i,hi,by rw [e];rfl,(h.period i hi).trans per,
      by rw [h.length_at hi,e];rfl⟩

end Records
end Burnside253.Paths.Track
end

-- Burnside253/TrackAll
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A realization for every word in the required strip. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Config m} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)}
open Descending (State live entry SetB)
open Marks (chain Frame)
variable {O : Config m} {W : Wd m}

abbrev Priorities := ℕ → SetB → SetB → Bool

theorem Cube.frames {hn : 1 ≤ n} (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O)
    (ties : Priorities) :
    ∃ A : Descending.Chain, Records g A ∧
      ∀ i, live A i → (entry A i).tie = ties i := by
  classical
  let value : ℕ → Descending.Entry := fun i =>
    ⟨p i,fun l b r => (g.w (Cube.patch i l b r) i : ℤ),ties i,
      fun l b r => decide (g.mark (Cube.patch i l b r) i 85),decide (n=191)⟩
  let A : Descending.Chain := List.ofFn (fun k : Fin N => value (k.val+1))
  have len : A.length = N := by simp [A]
  have atI (i) (hi : live A i) : entry A i = value i := by
    rw [entry,dite_eq_left hi]
    simp only [A,List.getElem_ofFn,Nat.sub_add_cancel hi.1]
  refine ⟨A,⟨len,?_,?_,?_,?_⟩,?_⟩
  · intro i hi; rw [atI i hi]
  · intro i hi l b r; rw [atI i hi]
  · intro i hi l b r; rw [atI i hi];exact decide_eq_true_iff
  · intro i hi; rw [atI i hi]
  · intro i hi; rw [atI i hi]

structure FamilyAt (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (lb : 229 ≤ n) (W : Wd m) (ties : Priorities) where
  frame : Descending.Chain
  w : State → Wd m
  start : State → ℕ → ℕ
  sheet : Sheet T D frame w start lb
  base : W = w zero
  priority : ∀ i, live frame i →
    (entry frame i).tie = ties i

theorem build_all (lb : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 83 W) (ties : Priorities) : Nonempty (FamilyAt T D lb W ties) := by
  obtain ⟨N,p,O,rfl,valid,cover,ix⟩ := initial lb sel hx
  let g := Cube.make (rules sel) valid
  obtain ⟨f,records,pri⟩ := g.frames ix ties
  exact ⟨⟨f,fun x => (g.v x).w,fun x i => ((g.v x).s i).start, records.sheet lb (widen hx (by decide)) cover,by rw [g.start],pri⟩⟩

noncomputable def family (lb : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 83 W) (ties : Priorities) : FamilyAt T D lb W ties :=
  Classical.choice (build_all lb sel hx ties)

namespace FamilyAt
variable {lb : 229 ≤ n} {ties : Priorities} (g : FamilyAt T D lb W ties)

noncomputable def answer : Wd m :=
  g.w (Incoming.solve g.frame n)

theorem orbit : Orbit T D lb W g.answer :=
  ⟨_,_,_,g.sheet,g.base,rfl⟩

theorem output : Strip T D 44 g.answer :=
  ⟨g.sheet.can _,g.sheet.models.output (by omega)⟩

theorem path : Connected T D (n-40) W g.answer := by
  conv => lhs;rw [g.base]
  exact g.sheet.trajectory

theorem invariant :
    (setData T D).toTower.cls (k+1) g.answer = (setData T D).toTower.cls (k+1) W ∧
      (W ≠ [] ↔ g.answer ≠ []) :=
  Paths.invariant g.sheet.selected (by omega) g.path

theorem models : Models (roots D n) n W g.answer := by
  conv => arg 3;rw [g.base]
  exact g.sheet.models

theorem small (fit : Fits (roots D n) (n-44) W) : g.answer = W :=
  g.models.small (by omega) fit

end FamilyAt

theorem all_output (lb : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 83 W) :
    ∃ B, Orbit T D lb W B ∧ Strip T D 44 B ∧ Connected T D (n-40) W B ∧
      (setData T D).toTower.cls (k+1) B = (setData T D).toTower.cls (k+1) W ∧
      (W ≠ [] ↔ B ≠ []) := by
  let g := family lb sel hx (fun _ _ _ => false)
  exact ⟨_,g.orbit,g.output,g.path,g.invariant⟩

end Burnside253.Paths.Track
end

-- Burnside253/VertexSolve
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! An interval of eighteen shifts of equal chain records gives ten
shifts of the chosen bits. Recover a conjugate tenth power directly
in the word returned by the descending choice, up to inversion. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c LocalGeometry
open FreeGroup (invRev)
open Descending (State Chain live entry)
variable {m n k N i r q K u b : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {L a U : Wd m}
    {A : Chain} {S : Set (Wd m)}

namespace LongList

/-- The first of the eighteen shifts may itself be inside a longer
periodic interval. This leaves optional room at either end to compare
the local records. -/
theorem solved_at (h : LongList N O p i r L a q K u)
    (e : O.w = L++(List.replicate q a).flatten++U)
    (v : Incoming.Valid A (n : ℤ)) (len : A.length = N)
    (lo : i ≤ b) (hi : b+17*r ≤ i+u*r)
    (same : ∀ t, b ≤ t → t+r ≤ b+18*r → entry A t = entry A (t+r)) :
    Repeat N O p (Incoming.solve A n) (b+4*r) r L a := by
  have pos := h.first
  have top := h.last
  rw [Nat.succ_mul] at top
  have first : live A b := by rw [live,len];omega
  have last : live A (b+18*r) := by rw [live,len];omega
  have bits := v.solve_ten h.gap first last same
  refine ⟨by omega,h.gap,by omega,⟨q,U,e,?_⟩,?_,?_⟩
  · exact fun j l r => h.block j (by omega) (by omega)
  · exact fun j l r => h.periods j (by omega) (by omega)
  · exact fun j l r => bits j l (by omega)

variable (h : LongList N O p i r L a q K 17)
include h

theorem solved (e : O.w = L++(List.replicate q a).flatten++U)
    (v : Incoming.Valid A (n : ℤ)) (len : A.length = N)
    (same : ∀ t, i ≤ t → t+r ≤ i+18*r → entry A t = entry A (t+r)) :
    Repeat N O p (Incoming.solve A n) (i+4*r) r L a :=
  h.solved_at e v len le_rfl le_rfl same

theorem recover (e : O.w = L++(List.replicate q a).flatten++U)
    (g : Cube T D hn N p O) (v : Incoming.Valid A (n : ℤ)) (len : A.length = N)
    (same : ∀ t, i ≤ t → t+r ≤ i+18*r → entry A t = entry A (t+r)) :
    ∃ Y, Conj (relN (setData T D).Rel (k+1)) a Y ∧
      (ten Y <:+: (g.v (Incoming.solve A n)).w ∨
       ten Y <:+: invRev (g.v (Incoming.solve A n)).w) :=
  (h.solved e v len same).recover g

theorem witness (e : O.w = L++(List.replicate q a).flatten++U)
    (g : Cube T D hn N p O) (v : Incoming.Valid A (n : ℤ)) (len : A.length = N)
    (same : ∀ t, i ≤ t → t+r ≤ i+18*r → entry A t = entry A (t+r))
    (can : (g.v (Incoming.solve A n)).w ∈ S) (inv : ∀ X, X ∈ S → invRev X ∈ S) :
    ∃ X ∈ S, ∃ Y, Conj (relN (setData T D).Rel (k+1)) a Y ∧ ten Y <:+: X := by
  obtain ⟨Y,cy,sub⟩ := h.recover e g v len same
  rcases sub with sub|sub
  · exact ⟨_,can,Y,cy,sub⟩
  · exact ⟨_,inv _ can,Y,cy,sub⟩

/-- Specialization to records of the actual cube. Validity of the
descending problem follows from the strip and the complete index. -/
theorem recorded (e : O.w = L++(List.replicate q a).flatten++U)
    {g : Cube T D hn N p O} (rec : Records g A) (lb : 229 ≤ n)
    (ix : Index (nextRoots T hn) N p O) (strip : Strip T D 84 O.w)
    (same : ∀ t, i ≤ t → t+r ≤ i+18*r → entry A t = entry A (t+r))
    (can : (g.v (Incoming.solve A n)).w ∈ S) (inv : ∀ X, X ∈ S → invRev X ∈ S) :
    ∃ X ∈ S, ∃ Y, Conj (relN (setData T D).Rel (k+1)) a Y ∧ ten Y <:+: X :=
  h.witness e g (rec.sheet lb strip ix.coverage).valid rec.length same can inv

end LongList

/-- The period field and the all-zero width are already known. For each
pair of sites only the other seven patches and the tie rule remain. -/
theorem LongList.same_entry (h : LongList N O p i r L a q K u)
    {g : Cube T D hn N p O} (rec : Records g A) {j : ℕ}
    (lo : i ≤ j) (hi : j ≤ i+u*r)
    (patches : ∀ l b d : Bool, l = true ∨ b = true ∨ d = true →
      g.w (Cube.patch j l b d) j = g.w (Cube.patch (j+r) l b d) (j+r))
    (tags : (entry A j).tag = (entry A (j+r)).tag)
    (tie : (entry A j).tie = (entry A (j+r)).tie) :
    entry A j = entry A (j+r) := by
  have top : (u+1)*r = u*r+r := Nat.succ_mul u r
  have left := rec.isOn.mpr (h.valid lo (by omega))
  have right := rec.isOn.mpr (h.valid (j:=j+r) (by omega) (by omega))
  have period : (entry A j).p = (entry A (j+r)).p := by
    rw [rec.period _ left,rec.period _ right,h.periods j lo hi]
  have table : (entry A j).F = (entry A (j+r)).F := by
    funext l b d
    rw [rec.reading _ left,rec.reading _ right]
    by_cases active : l = true ∨ b = true ∨ d = true
    · rw [patches l b d active]
    have : l = false ∧ b = false ∧ d = false := by simpa using active
    obtain ⟨rfl,rfl,rfl⟩ := this
    rw [Cube.base_patch,Cube.base_patch,Cube.w,Cube.w,g.start,h.widths _ lo hi]
  have ext {x y : Descending.Entry} (hp : x.p = y.p) (hf : x.F = y.F) (ht : x.tie = y.tie) (hg : x.tag = y.tag) (hb : x.bonus = y.bonus) :
      x = y := by
    cases x; cases y
    simp only at hp hf ht hg hb
    congr
  exact ext period table tie tags ((rec.boost _ left).trans (rec.boost _ right).symm)

end Burnside253.Paths.Track
end

-- Burnside253/HiddenQuiet
section
-- SPDX-License-Identifier: GPL-3.0-only




namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State Chain next silent site flat)
open Square (Bar Span)
open Marked (reflect_lt)
open FreeGroup (invRev)
variable {m n k i j t N M : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {Y : Config m} {q : ℕ → ℕ} {hn : 1 ≤ n} {b : State} {B : Chain}
    {f : Cube T D hn M q Y}

def WideGap (F : Roots (Fin m × Bool)) (X : Wd m) (I J : Span) : Prop :=
  ∃ a H, Bar F X a H ∧ I.start < H.start ∧ H.start < J.start ∧
    Hidden.Sufficient F X a H J

namespace WideGap
variable {X : Wd m} {I J : Span}

theorem mirror (wide : WideGap (nextRoots T hn) X I J)
    (sel : D.Rel = Selection.nextRel T k) {p r}
    (left : Bar (nextRoots T hn) X p I) (right : Bar (nextRoots T hn) X r J) :
    WideGap (nextRoots T hn) (invRev X) (J.reflect X.length) (I.reflect X.length) := by
  obtain ⟨a,H,h,l,s,w|⟨u,c,K,v,x,y,z⟩⟩ := wide
  · exact ⟨_,_,h.mirror sel,(reflect_lt h right).mpr s,(reflect_lt left h).mpr l,.inl w⟩
  exact ⟨_,_,v.mirror sel,(reflect_lt v right).mpr y,(reflect_lt left v).mpr (l.trans x),
    .inr ⟨z,_,_,h.mirror sel,(reflect_lt h v).mpr x,(reflect_lt left h).mpr l,u⟩⟩

theorem buffer {F} (wide : WideGap F X I J) {p}
    (left : Bar F X p I) :
    ∃ a H, Bar F X a H ∧ I.start < H.start ∧ H.start < J.start ∧ Hidden.Buffer a H I := by
  obtain ⟨a,H,h,l,s,w|⟨u,c,K,v,x,y,z⟩⟩ := wide
  · exact ⟨_,_,h,l,s,.inl (by omega)⟩
  refine ⟨_,_,v,l.trans x,y,.inr ⟨by omega,.inl ?_⟩⟩
  have leftC := (left.contact h l).2
  have rightC := (h.contact v x).1
  simp only [Span.contact,Span.stop] at leftC rightC ⊢
  omega

end WideGap
namespace Cube
variable (f : Cube T D hn M q Y)

def BufferAt (b : State) (j t : ℕ) : Prop :=
  ∃ r I, Bar (nextRoots T hn) (f.v b).w r I ∧ Hidden.Buffer r I ((f.v b).s j) ∧
    ((((f.v b).s j).start < I.start ∧ I.start < ((f.v b).s t).start) ∨
      (((f.v b).s t).start < I.start ∧ I.start < ((f.v b).s j).start))

private theorem buffer_pair (hi : On M i) (hj : On M j)
    (wide : WideGap (nextRoots T hn) (f.v b).w ((f.v b).s i) ((f.v b).s j)) :
    f.BufferAt b i j ∧ f.BufferAt b j i := by
  obtain ⟨_,_,h,l,r,z⟩ := wide.buffer ((f.valid b).bar i hi)
  refine ⟨⟨_,_,h,z,.inl ⟨l,r⟩⟩,?_⟩
  obtain ⟨a,H,g,x,y,w|⟨u,c,K,v,d,e,k⟩⟩ := wide
  · exact ⟨_,_,g,.inl (by omega),.inr ⟨x,y⟩⟩
  refine ⟨_,_,g,.inr ⟨by omega,.inr ?_⟩,.inr ⟨x,y⟩⟩
  have one := (g.contact v d).2
  have two := (v.contact ((f.valid b).bar j hj) e).1
  simp only [Span.contact,Span.stop] at one two ⊢
  omega

private theorem flip_side (hi : On M i)
    (large : b i = true → f.w b i + 31*q i ≤ n*q i + 2) :
    let y := Function.update b i (!b i)
    Square.Side T D (q i) (f.v b).w (f.v y).w ((f.v b).s i) ((f.v y).s i) ∧
    (∀ j, On M j → j < i → ((f.v b).s j).start = ((f.v y).s j).start) ∧
    (∀ j, On M j → i < j →
      (((f.v b).s j).reflect (f.v b).w.length).start =
      (((f.v y).s j).reflect (f.v y).w.length).start) := by
  cases e : b i
  · have ed := f.next hi e
    exact ⟨ed.side,fun _ hj lt => (ed.left _ hj lt).same,fun _ hj lt => Front.same (ed.right _ hj lt)⟩
  have ed := f.pair hi b
  rw [←e,Function.update_eq_self] at ed
  refine ⟨?_,fun _ hj lt => (ed.left _ hj lt).same.symm,fun _ hj lt => (Front.same (ed.right _ hj lt)).symm⟩
  have big := large e
  have hi' := (ed.side.cost f.rules.selected).2
  unfold Cube.w at big
  obtain ⟨C,K,ret⟩ := ((f.valid b).bar _ hi).turn f.rules.selected ed.side.can (by omega)
  obtain ⟨rfl,rfl⟩ := Transport.undo_side ed.side ret f.rules.selected
  exact ret

private theorem unchanged (hj : On M j) (ht : On M t)
    (shield : f.BufferAt b j t) (large : b t = true → f.w b t + 31*q t ≤ n*q t + 2) :
    f.w b j = f.w (Function.update b t (!b t)) j := by
  obtain ⟨turn,lp,rp⟩ := f.flip_side ht large
  have old := (f.valid b).bar j hj
  have nw := (f.valid (Function.update b t (!b t))).bar j hj
  obtain ⟨r,I,bar,room,between⟩ := shield
  have ord {u v} (hu : On M u) (hv : On M v)
      (lt : ((f.v b).s u).start < ((f.v b).s v).start) : u < v := by
    rcases lt_trichotomy u v with a|rfl|a
    · exact a
    · exact (lt_irrefl _ lt).elim
    · exact (lt.not_ge ((f.valid b).lt v u hv hu a).le).elim
  rcases between with ⟨l,h⟩|⟨l,h⟩
  · exact Hidden.keep turn f.rules.selected old nw (lp _ hj (ord hj ht (l.trans h))) bar l h room
  · have out := Hidden.keep (turn.mirror f.rules.selected) f.rules.selected
      (old.mirror f.rules.selected) (nw.mirror f.rules.selected) (rp _ hj (ord ht hj (l.trans h)))
      (bar.mirror f.rules.selected) ((reflect_lt bar old).mpr h) ((reflect_lt ((f.valid b).bar _ ht) bar).mpr l)
      (room.reflect bar.bound old.bound)
    exact out

private theorem after_right (mix : PairMix T) (hi : On M i) (hj : On M j) (lt : i < j)
    (large : b j = true → f.w b j + 31*q j ≤ n*q j + 2)
    (wide : WideGap (nextRoots T hn) (f.v b).w ((f.v b).s i) ((f.v b).s j)) :
    f.BufferAt (Function.update b j (!b j)) j i := by
  obtain ⟨ed,lf,_⟩ := f.flip_side hj large
  obtain ⟨a,H,h,ih,hj',bd⟩ := wide
  obtain ⟨K,k,s,t,z⟩ := Hidden.carry mix ed f.rules.selected h hj' bd
  exact ⟨_,_,k,z,.inr ⟨by rw [←lf _ hi lt,s];exact ih,t⟩⟩

private theorem after_left (mix : PairMix T) (hi : On M i) (hj : On M j) (lt : i < j)
    (large : b i = true → f.w b i + 31*q i ≤ n*q i + 2)
    (wide : WideGap (nextRoots T hn) (f.v b).w ((f.v b).s i) ((f.v b).s j)) :
    f.BufferAt (Function.update b i (!b i)) i j := by
  let x := Function.update b i (!b i)
  obtain ⟨ed,_,rt⟩ := f.flip_side hi large
  have left := (f.valid b).bar i hi
  have right := (f.valid b).bar j hj
  have left' := (f.valid x).bar i hi
  have right' := (f.valid x).bar j hj
  obtain ⟨a,H,h,ih,hj',bd⟩ := wide.mirror f.rules.selected left right
  obtain ⟨K,k,s,t,z⟩ := Hidden.carry mix (ed.mirror f.rules.selected) f.rules.selected h hj' bd
  have un : Bar (nextRoots T hn) (f.v x).w a (K.reflect (f.v x).w.length) := by
    have h' := k.mirror f.rules.selected
    rwa [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at h'
  have fit := k.bound
  rw [FreeGroup.invRev_length] at fit
  have fit' := (left'.mirror f.rules.selected).bound
  rw [FreeGroup.invRev_length] at fit'
  have zz := z.reflect fit fit'
  rw [Span.refl_twice left'.bound] at zz
  refine ⟨_,_,un,zz,.inl ⟨(reflect_lt left' un).mp ?_,(reflect_lt un right').mp ?_⟩⟩
  · rw [Span.refl_twice fit];exact t
  rw [Span.refl_twice fit,←rt _ hj lt,s]
  exact ih

end Cube

namespace Records
variable (hf : Records f B)
include hf

private theorem shield_row (hj : On M j) {d : Bool}
    (ht : On M (next j (!d))) (shield : f.BufferAt b j (next j (!d)))
    (large : b (next j (!d)) = true → f.w b (next j (!d)) + 31*q (next j (!d)) ≤ n*q (next j (!d)) + 2) (l r : Bool) :
    (site B j d).F l (b j) r = (site B j d).F false (b j) r := by
  have move := f.unchanged hj ht shield large
  have e : f.w (Function.update b (next j (!d)) true) j =
      f.w (Function.update b (next j (!d)) false) j := by
    cases bit : b (next j (!d))
    · simp only [bit,Bool.not_false] at move
      rw [← bit,Function.update_eq_self]
      exact move.symm
    · simp only [bit,Bool.not_true] at move
      rw [← bit,Function.update_eq_self]
      exact move
  have read (x : State) := hf.length_at (hf.isOn.mpr hj) x
  have eq := (read (Function.update b (next j (!d)) true)).trans
    ((congrArg Nat.cast e).trans (read (Function.update b (next j (!d)) false)).symm)
  have add : (Descending.entry B j).F true (b j) true + (Descending.entry B j).F false (b j) false =
      (Descending.entry B j).F true (b j) false + (Descending.entry B j).F false (b j) true := by
    simp only [hf.reading _ (hf.isOn.mpr hj)]
    exact_mod_cast f.additive hj (b j)
  simp only [Sweep.len,site,↓reduceIte] at eq
  have pos := hj.1
  cases d <;> simp only [next,Bool.not_true,Bool.not_false,Bool.false_eq_true,
    ↓reduceIte] at eq
  · rw [Function.update_self,Function.update_self,
      Function.update_of_ne (by omega : j-1 ≠ j+1),
      Function.update_of_ne (by omega : j ≠ j+1),
      Function.update_of_ne (by omega : j-1 ≠ j+1),
      Function.update_of_ne (by omega : j ≠ j+1)] at eq
    cases h : b (j-1) <;> rw [h] at eq <;> cases l <;> cases r <;>
      simp only [site,Bool.false_eq_true,↓reduceIte] <;> omega
  · rw [Function.update_self,Function.update_self,
      Function.update_of_ne (by omega : j ≠ j-1),
      Function.update_of_ne (by omega : j+1 ≠ j-1),
      Function.update_of_ne (by omega : j ≠ j-1),
      Function.update_of_ne (by omega : j+1 ≠ j-1)] at eq
    cases h : b (j+1) <;> rw [h] at eq <;> cases l <;> cases r <;>
      simp only [site,↓reduceIte] <;> omega

theorem quiet_hidden (mix : PairMix T) (ht : On M t) (hj : On M (t+1))
    (large : b t = true → f.w b t + 31*q t ≤ n*q t + 2)
    (large' : b (t+1) = true → f.w b (t+1) + 31*q (t+1) ≤ n*q (t+1) + 2)
    (wide : WideGap (nextRoots T hn) (f.v b).w ((f.v b).s t) ((f.v b).s (t+1))) :
    silent B t true ∧ silent B (t+1) false := by
  obtain ⟨now,right⟩ := f.buffer_pair ht hj wide
  have left : flat (site B t true) := by
    intro l s
    have e := hf.shield_row (d:=false) ht hj now large' true l
    have v := hf.shield_row (d:=false) ht hj (f.after_left (i:=t) (j:=t+1) mix ht hj (by omega) large wide)
      (by
        change Function.update b t (!b t) (t+1) = true →
          f.w (Function.update b t (!b t)) (t+1) + 31*q (t+1) ≤ n*q (t+1) + 2
        rw [Function.update_of_ne (by omega : t+1 ≠ t),← f.unchanged hj ht right large]
        exact large') true l
    rw [Function.update_self] at v
    cases eq : b t <;> rw [eq] at e v <;> cases s <;> first | exact e.symm | exact v.symm
  have flatR : flat (site B (t+1) false) := by
    intro l s
    have e := hf.shield_row (d:=true) hj ht right large true l
    have v := hf.shield_row (d:=true) hj ht (f.after_right (i:=t) (j:=t+1) mix ht hj (by omega) large' wide)
      (by
        change Function.update b (t+1) (!b (t+1)) t = true →
          f.w (Function.update b (t+1) (!b (t+1))) t + 31*q t ≤ n*q t + 2
        rw [Function.update_of_ne (by omega : t ≠ t+1),← f.unchanged ht hj now large']
        exact large) true l
    rw [Function.update_self] at v
    cases eq : b (t+1) <;> rw [eq] at e v <;> cases s <;> first | exact e.symm | exact v.symm
  exact ⟨.inr ⟨left,flatR⟩,.inr ⟨flatR,left⟩⟩

end Records
end Burnside253.Paths.Track
#print axioms Burnside253.Paths.Track.Records.quiet_hidden
end

-- Burnside253/ChooseForceCube
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A short vertex repeats its bits on every interior matching table.
No initial strip bound is imposed on the cube, and no priority is compared. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 LocalGeometry
open Descending (Chain State entry live site)
open Cube (patch)
variable {m n k N i j r q K u : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {L a U : Wd m} {A : Chain}
    {g : Cube T D hn N p O} {x y : State}

namespace Records
variable (rec : Records g A)
include rec

/-- Cost inequalities need only the edges of the cube. -/
theorem force_valid : Incoming.Valid A n := by
  constructor
  refine Descending.of_edits (S:=(nextRoots T hn).family) ?_ ?_ ?_ (fun _ ht => rec.ends ht) (by intro i hi; rw [rec.boost _ hi];simp;omega)
  · intro t ht
    rw [rec.period t ht]
    exact ((g.valid zero).bar t (rec.isOn.mp ht)).pos
  · intro t ht l b d
    let z : State := fun v => if v = t-1 then l else d
    obtain ⟨L,U,R,a,S,X,G,Y,ready,corr,per,_,_,_,_,w,v⟩ :=
      (g.pair (rec.isOn.mp ht) z).side
    have left : z (t-1) = l := by simp [z]
    have right : z (t+1) = d := by simp [z,show t+1 ≠ t-1 by omega]
    have read := fun s => (Sheet.length_update ht z s).symm.trans
      (rec.length_at ht (Function.update z t s))
    have end₀ := (read false).trans (congrArg Nat.cast w)
    have end₁ := (read true).trans (congrArg Nat.cast v)
    rw [left,right] at end₀ end₁
    obtain ⟨lo,up,_⟩ := ready.cost g.rules.selected corr
    have lower : (n:ℤ)*a.length+2 ≤ (U.length:ℤ)+G.length+20*a.length := by exact_mod_cast lo
    have upper : (U.length:ℤ)+G.length+2 ≤ (n:ℤ)*a.length+20*a.length := by exact_mod_cast up
    have period : (site A t true).p = a.length := (rec.period _ ht).trans per
    cases b <;> simp only [Adaptive.Site.H,Bool.not_false,Bool.not_true,end₀,end₁,period] <;> omega
  · intro t ht d l b v w
    cases v <;> cases w
    · exact .inl rfl
    · exact (rec.edit ht d l b).edit g.rules.selected
    · exact (rec.edit ht d l b).symm.edit g.rules.selected
    · exact .inl rfl

end Records
end Burnside253.Paths.Track
end

-- Burnside253/CubeCore
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! Every fully indexed cube contains a core state. To pass from the
table inequalities to the word we only need coverage at the chosen
state, even if the initial word lies outside strip 84. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Descending (Chain State live site)
open Sweep (Width len bound)
variable {m n k N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {A : Chain}
    {g : Cube T D hn N p O} {x : State}

namespace Records
variable (h : Records g A) (ix : Index (nextRoots T hn) N p O)
include h ix

theorem covered_state {a U : Wd m} (ha : a ∈ roots D n)
    (sub : U <:+: (g.v x).w) (fr : FracPower a U) (long : 95*a.length < U.length) :
    ∃ i, live A i ∧ (site A i true).p = a.length ∧ (U.length:ℤ) ≤ len A x i := by
  obtain ⟨L,R,eq⟩ := sub
  rw [← nextRoots_eq T D hn g.rules.selected] at ha
  obtain ⟨u,hu,per,_,_,le⟩ := Marks.cover ha fr eq.symm (by omega)
  obtain ⟨i,hi,st,pp⟩ := ((g.reach x).coverage g.rules.selected ix.coverage).final
    (g.valid x).toOrdered u hu (by omega)
  have li := h.isOn.mpr hi
  refine ⟨i,li,(h.period i li).trans (pp.trans per),?_⟩
  rw [h.length_at li,st]
  exact_mod_cast le

/-- All possible unlisted readings already satisfy this bound when
the doubled threshold is at least 190. -/
theorem state_fit {q : ℕ} (limit : 190 ≤ n+q) (hx : Width A n q x) :
    Strip T D q (g.v x).w := by
  refine ⟨(g.valid x).can,?_⟩
  intro a ha U sub fr
  by_cases long : 95*a.length < U.length
  · obtain ⟨j,hj,per,le⟩ := h.covered_state ix ha sub fr long
    have b := hx j hj
    unfold bound at b
    rw [per] at b
    have t : 2*(U.length:ℤ) ≤ ((n:ℤ)+q)*a.length := by omega
    exact_mod_cast t
  · have := Nat.mul_le_mul_right a.length limit
    omega

theorem solve_strip (lb : 146 ≤ n) :
    Strip T D 44 (g.v (Incoming.solve A n)).w :=
  h.state_fit ix (by omega) (Sweep.output_width h.force_valid.toGood)

theorem keep_core (lb : 149 ≤ n) (x : State) :
    Core T D (g.v (Sweep.keepTarget A n x)).w :=
  h.state_fit ix (q:=41) (by omega) (Sweep.keep_target_core h.force_valid.toGood x)

end Records

theorem Cube.core_state (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O)
    (lb : 229 ≤ n) :
    ∃ x, Core T D (g.v x).w ∧ (setData T D).toTower.cls (k+1) (g.v x).w =
      (setData T D).toTower.cls (k+1) O.w := by
  obtain ⟨_,h,_⟩ := g.frames ix (fun _ _ _ => false)
  exact ⟨_,h.keep_core ix (by omega) zero,(g.reach _).value g.rules.selected⟩

end Burnside253.Paths.Track
end

-- Burnside253/VertexFive
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Five nonzero local comparisons suffice. The untouched width comes
from the initial list. The two widths with both neighbours turned are
determined by the additive identity for a cube. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72c LocalGeometry
open FreeGroup (invRev)
open Descending (Chain entry)
open Cube (patch)
variable {m n k N i j j' r q K u : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {L a U : Wd m}
    {A : Chain} {S : Set (Wd m)} {g : Cube T D hn N p O}

/-- The middle turn alone and either neighbour with either middle bit. -/
def FiveAt (g : Cube T D hn N p O) (j j' : ℕ) : Prop :=
  g.w (patch j false true false) j = g.w (patch j' false true false) j' ∧
  (∀ b, g.w (patch j true b false) j = g.w (patch j' true b false) j') ∧
   ∀ b, g.w (patch j false b true) j = g.w (patch j' false b true) j'

/-- The only local comparisons needed at interior sites for the
23-copy argument. -/
def Five (g : Cube T D hn N p O) (A : Chain) (L a : Wd m) (q K : ℕ) : Prop :=
  ∀ i r, LongList N O p i r L a q K 19 →
    ∀ t, i < t → t < i+19*r → FiveAt g t (t+r) ∧ (entry A t).tie = (entry A (t+r)).tie

/-- Reconstruct the three missing widths from the initial width and
additivity. This comparison does not refer to the chain or the priorities. -/
theorem FiveAt.full (h : FiveAt g j j') (hj : On N j) (hj' : On N j')
    (width : (O.s j).width = (O.s j').width) (l b d : Bool) :
    g.w (patch j l b d) j = g.w (patch j' l b d) j' := by
  have center (v : Bool) : g.w (patch j false v false) j = g.w (patch j' false v false) j' := by
    cases v with
    | false => rw [Cube.base_patch,Cube.base_patch,Cube.w,Cube.w,g.start,width]
    | true => exact h.1
  cases l <;> cases d
  · exact center b
  · exact h.2.2 b
  · exact h.2.1 b
  · have add := g.additive hj b
    rw [center b,h.2.1 b,h.2.2 b] at add
    exact Nat.add_right_cancel (add.trans (g.additive hj' b).symm)

end Burnside253.Paths.Track
end

-- Burnside253/VertexLocal
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! All eight entries of the middle table are determined by the
three original phases and the relative old prefix classes. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open FreeGroup (invRev)
open Descending (State)
open Cube (patch)
variable {m n k N N' i i' j j' r q K u : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D D' : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ} {x y : State}
    {O O' : Config m} {L a U : Wd m}
local notation "cv" => T.toTower.cls k
local notation "G" => FreeGroup (Fin m) ⧸ T.toTower.N k

namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D' hn N' p' O')

theorem three_width {z : G}
    (data : ∀ t : ℕ, t ≤ 2 → On N (i+t) ∧ On N' (i'+t) ∧
      O.phase p (i+t) = O'.phase p' (i'+t) ∧
      cv (O'.pre (i'+t)) = z*cv (O.pre (i+t)) ∧ x (i+t) = y (i'+t)) :
    g.w x (i+1) = f.w y (i'+1) := by
  obtain ⟨u,u',a,pa,ba⟩ := data 0 (by decide)
  obtain ⟨v,v',b,pb,bb⟩ := data 1 (by decide)
  obtain ⟨w,w',c,pc,bc⟩ := data 2 le_rfl
  have left := g.link f u u' a ba pa
  have mid := g.link f v v' b bb pb
  have right := g.link f w w' c bc pc
  have l := g.link_step f u u' a ba pa
  have h := g.link_step f v v' b bb pb
  change f.corr y (i'+2)*z*(g.corr x (i+2))⁻¹ = f.corr y (i'+1)*z*(g.corr x (i+1))⁻¹ at h
  change f.corr y (i'+1)*z*(g.corr x (i+1))⁻¹ = f.corr y i'*z*(g.corr x i)⁻¹ at l
  simp only [Nat.add_zero] at u u' a left
  rw [h,l] at right
  rw [l] at mid
  exact eq_middle (g.valid x).toOrdered (f.valid y).toOrdered (g.valid x).can (f.valid y).can
    u v w (by omega) (by omega) u' v' w' (by omega) (by omega)
    (by rw [← g.phase_length u,← f.phase_length u',a])
    (by rw [← g.phase_length v,← f.phase_length v',b])
    (by rw [← g.phase_length w,← f.phase_length w',c]) left mid right

theorem three_table {z : G}
    (data : ∀ t : ℕ, t ≤ 2 → On N (i+t) ∧ On N' (i'+t) ∧
      O.phase p (i+t) = O'.phase p' (i'+t) ∧
      cv (O'.pre (i'+t)) = z*cv (O.pre (i+t))) (l b d : Bool) :
    g.w (patch (i+1) l b d) (i+1) = f.w (patch (i'+1) l b d) (i'+1) := by
  apply g.three_width f (z:=z)
  intro t ht
  obtain ⟨u,v,a,c⟩ := data t ht
  refine ⟨u,v,a,c,?_⟩
  simp only [patch,Nat.add_sub_cancel,Nat.add_left_cancel_iff,Nat.add_eq_left,
    show i+t = i+1+1 ↔ t=2 by omega, show i'+t = i'+1+1 ↔ t=2 by omega]

end Cube

namespace LongList
variable (h : LongList N O p i r L a q K u)
include h

theorem tables (g : Cube T D hn N p O)
    (e : O.w = L++(List.replicate q a).flatten++U)
    (lo : i < j) (hi : j < i+u*r) (l b d : Bool) :
    g.w (patch j l b d) j = g.w (patch (j+r) l b d) (j+r) := by
  have pos := h.first
  have top : (u+1)*r = u*r+r := Nat.succ_mul u r
  have key := g.three_table g (i:=j-1) (i':=j-1+r) (z:=cv (L++a++invRev L))
  rw [show j-1+1=j by omega,show j-1+r+1=j+r by omega] at key
  refine key ?_ l b d
  intro t ht
  rw [show j-1+r+t = j-1+t+r by omega]
  obtain ⟨s,sl,sr,le⟩ := h.block (j-1+t) (by omega) (by omega)
  exact ⟨h.valid (by omega) (by omega),h.valid (by omega) (by omega),
    O.vertex_period T e sl sr (h.periods _ (by omega) (by omega)) le⟩

theorem compares (g : Cube T D hn N p O)
    (e : O.w = L++(List.replicate q a).flatten++U)
    (lo : i < j) (hi : j < i+u*r) : FiveAt g j (j+r) :=
  ⟨h.tables g e lo hi ..,fun _ => h.tables g e lo hi ..,fun _ => h.tables g e lo hi ..⟩

end LongList
end Burnside253.Paths.Track
end

-- Burnside253/Phase203
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Complementary readings cannot both miss 86 clean cuts.
Transport is independent of the choice of a cyclic order on the alphabet. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k p q d j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
    {A B : Wd m} {I J K : Span}

theorem complementary_marks (e : Square.Side T D p A B I J) (sel : D.Rel = Selection.nextRel T k)
    (budget : 2*j+21 ≤ n) :
    Marked (nextRoots T hn) A p I j ∨ Marked (nextRoots T hn) B p J j := by
  by_cases tiny : j < 2
  · exact .inl (Marked.of_long (e.bars sel hn).1
      (le_trans (Nat.mul_le_mul_right _ (show j+1 ≤ 10 by omega)) (e.bars sel hn).1.large))
  obtain ⟨old,now⟩ := e.bars sel hn
  obtain ⟨_,x,hx,px,rx⟩ := old
  obtain ⟨_,y,hy,py,ry⟩ := now.mirror sel
  obtain ⟨l,r,ll,rr,_,le,phase⟩ := e.corner_phase sel rx ry px py
  obtain ⟨a,lo,hi,ca⟩ := x.exists_clean_at I.start
  by_cases fst : a + j*p ≤ I.stop
  · exact .inl ⟨x,hx,px,rx,a,lo,fst,ca⟩
  right
  apply Marked.unmirror now (by omega)
  let u := a+(j+10)*p-l
  have start : l+u=a+(j+10)*p := by
    unfold u
    rw [Nat.add_mul]
    omega
  have clean : x.clean (l+u) := by
    rw [start,←px]
    exact (x.clean_mul _ _).mpr ca
  have eq (i : ℕ) : x.letter (l+u+i) = y.letter (r+u+i) := by
    rw [Nat.add_assoc,Nat.add_assoc,phase]
  refine ⟨y,hy,py,ry,r+u,by omega,?_,(Line.clean_transfer (px.trans py.symm) eq).mp clean⟩
  have b := Nat.mul_le_mul_right p budget
  rw [Nat.add_mul, Nat.mul_assoc] at b
  rw [Nat.add_mul] at start
  omega

namespace Marked

private theorem clean_near_right {α : Type} {S : Family α} {x y : Line α} {s u r : ℕ}
    (h : Match x y s u) (hx : S.current x) (hy : S.current y)
    (ne : x ≠ y) (small : y.p ≤ x.p) (hi : r ≤ s+u) (cl : x.clean r) :
    r < s+x.p := by
  by_contra! bad
  obtain ⟨_,sum,eq⟩ := overlap hx hy ne h
  let d := x.p-y.p
  have hd : y.p+d = x.p := Nat.add_sub_of_le small
  have lt : y.p < x.p := lt_of_le_of_ne small (fun e => by have := eq e.symm;omega)
  have := y.pos
  apply cl d (by omega) (by omega)
  intro i il
  have e := h (r+i-d-y.p) (by omega) (by omega)
  have f := h (r+i-d) (by omega) (by omega)
  rw [show r+x.p+i-d = r+i-d+x.p by omega,x.periodic,f,
    show r+i-d = (r+i-d-y.p)+y.p by omega,y.periodic,←e]
  conv => rhs; rw [
    show r+i = r+i-d-y.p+x.p by omega,x.periodic]

theorem pay_near_front (cheap : q ≤ p) (h : Marked F A p I (j+11)) (now : Bar F B p K)
    (right : Bar F A q J) (lt : I.start < J.start)
    (same : I.start = K.start) (full : SamePrefix A B (I.start+p))
    (loss : I.width ≤ K.width+10*p+I.contact J) : Marked F B p K j := by
  have early := (show Bar F A p I by
    obtain ⟨x,c,e,r,rest⟩ := h
    have := Marked.width (show Marked F A p I (j+11) from ⟨x,c,e,r,rest⟩)
    rw [Nat.add_mul] at this
    exact Bar.of_long (by omega) c e r).order right lt
  obtain ⟨x,cx,rfl,rx,a,lo,hi,clean⟩ := h
  obtain ⟨_,y,cy,py,ry⟩ := now
  obtain ⟨_,z,cz,pz,rz⟩ := right
  have ck := (x.clean_mul _ (j+11)).mpr clean
  have upper : a+(j+11)*x.p < J.start+x.p := by
    by_cases inter : J.start ≤ I.stop
    · have mt : Match x z J.start (I.contact J) :=
        rx.common rz.toReads lt.le le_rfl le_rfl early.le
      exact clean_near_right mt cx cz (rx.distinct rz lt early inter) (by omega)
        (by rw [Span.contact, Nat.add_sub_of_le inter];exact hi) ck
    · have := x.pos;omega
  rw [Nat.add_mul] at hi upper
  have endpos : a+j*x.p ≤ K.stop := by
    unfold Span.contact at loss
    unfold Span.stop at loss hi ⊢
    omega
  have eq : x = y := by
    apply eq_of_one (s:=I.start) (n:=x.p) _ py.symm le_rfl
    intro i l u
    apply Option.some.inj
    rw [←rx.at_pos _ l (by omega),full i u,
      ry.at_pos _ (by omega) (by unfold Span.stop;omega)]
  subst y
  exact ⟨x,cy,py,ry,a,by omega,endpos,clean⟩


theorem slide_near_front (cheap : q ≤ p) {I' J' : Span} (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (before : Bar (nextRoots T hn) A p I) (after : Bar (nextRoots T hn) B p I')
    (lt : I.start < J.start) (lt' : I'.start < J'.start) (keep : Front p d A B I I')
    (big : 45 ≤ j) (budget : d ≤ 21*p) :
    (Marked (nextRoots T hn) A p I (j+11) → Marked (nextRoots T hn) B p I' j) ∧
    (Marked (nextRoots T hn) B p I' (j+11) → Marked (nextRoots T hn) A p I j) := by
  obtain ⟨old,now⟩ := ed.bars sel hn
  have mult := Nat.mul_le_mul_right p big
  constructor
  · intro h
    have size := h.width
    rw [Nat.add_mul] at size
    apply h.pay_near_front cheap after old lt keep.same (take_prefix keep.full keep.same)
    have := (before.contact old lt).1
    exact (ed.loss_left sel before after keep.same (by omega)).le
  · intro h
    have size := h.width
    rw [Nat.add_mul] at size
    have gain := keep.gain
    apply h.pay_near_front cheap before now lt' keep.same.symm (take_prefix keep.full.symm keep.same.symm)
    exact (ed.gain_left sel before after lt keep.same (by omega)).le

theorem slide_near_back (cheap : q ≤ p) {I' J' : Span} (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (before : Bar (nextRoots T hn) A p I) (after : Bar (nextRoots T hn) B p I')
    (lt : J.start < I.start) (lt' : J'.start < I'.start) (keep : Back p d A B I I')
    (big : 45 ≤ j) (budget : d ≤ 21*p) :
    (Marked (nextRoots T hn) A p I (j+11) → Marked (nextRoots T hn) B p I' j) ∧
    (Marked (nextRoots T hn) B p I' (j+11) → Marked (nextRoots T hn) A p I j) := by
  obtain ⟨old,now⟩ := ed.bars sel hn
  obtain ⟨left,right⟩ := slide_near_front cheap (ed.mirror sel) sel (before.mirror sel) (after.mirror sel)
    ((Marked.reflect_lt old before).mpr lt) ((Marked.reflect_lt now after).mpr lt') keep big budget
  exact ⟨fun h => unmirror after (by omega) (left (h.mirror (by omega) (before.mirror sel))),
    fun h => unmirror before (by omega) (right (h.mirror (by omega) (after.mirror sel)))⟩

end Marked
end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (State live Chain entry site orientedTag)
variable {m n k p q d j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
    {A B : Wd m} {I J : Span}

theorem Marked.equal_front (h : Bar F A p I) (u : Bar F B p J)
    (keep : Front p d A B I J) (eq : I.width = J.width) :
    Marked F A p I j ↔ Marked F B p J j := by
  have same := Marked.take_prefix keep.full keep.same
  exact ⟨fun t => t.copy_front u keep.same same (by have := h.1; omega) eq.le,
    fun t => t.copy_front h keep.same.symm (Marked.take_prefix keep.full.symm keep.same.symm)
      (by have := u.1;omega) eq.ge⟩

theorem Marked.equal_back (h : Bar (nextRoots T hn) A p I) (u : Bar (nextRoots T hn) B p J)
    (keep : Back p d A B I J) (eq : I.width = J.width)
    (sel : D.Rel = Selection.nextRel T k) :
    Marked (nextRoots T hn) A p I 85 ↔ Marked (nextRoots T hn) B p J 85 := by
  have l := h.mirror sel
  have r := u.mirror sel
  have e := Marked.equal_front (j:=85) l r keep (by rw [Span.width_reflect,Span.width_reflect,eq])
  exact ⟨fun t => unmirror u (by decide) (e.mp (t.mirror (by decide) l)),
    fun t => unmirror h (by decide) (e.mpr (t.mirror (by decide) r))⟩

section
variable {N i : ℕ} {r : ℕ → ℕ} {O : Config m} {C : Chain}

namespace Cube
variable (g : Cube T D hn N r O)

theorem mark_far (hi : On N i) (hj : On N j) (away : j+1 < i ∨ i+1 < j)
    (x : State) : g.mark (Function.update x j false) i 85 ↔ g.mark (Function.update x j true) i 85 := by
  have e := g.pair hj x
  have eq := g.far hi hj away x
  unfold mark
  rcases away with lt|gt
  · exact Marked.equal_back ((g.valid _).bar _ hi) ((g.valid _).bar _ hi)
      (e.right _ hi (by omega)) eq g.rules.selected
  · exact Marked.equal_front ((g.valid _).bar _ hi) ((g.valid _).bar _ hi)
      (e.left _ hi (by omega)) eq

theorem mark_reduce (hi : On N i) (x : State) :
    g.mark x i 85 ↔ g.mark (patch i (x (i-1)) (x i) (x (i+1))) i 85 := by
  by_cases h : ∃ j ∈ active N x, j+1 < i ∨ i+1 < j
  · obtain ⟨j,mj,away⟩ := h
    obtain ⟨hj,hx⟩ := mem_active.mp mj
    have eq := g.mark_far hi hj away x
    rw [← hx,Function.update_eq_self] at eq
    rw [← eq,mark_reduce hi (Function.update x j false)]
    rw [Function.update_of_ne (show i-1 ≠ j by omega),Function.update_of_ne (show i ≠ j by omega),
      Function.update_of_ne (show i+1 ≠ j by omega)]
  · have same : g.v x = g.v (patch i (x (i-1)) (x i) (x (i+1))) := by
      apply g.agree
      intro j hj
      simp only [patch]
      split_ifs with e f d
      · rw [e]
      · rw [f]
      · rw [d]
      by_contra! bad
      have y : x j = true := by cases k : x j <;> simp_all
      exact h ⟨j,mem_active.mpr ⟨hj,y⟩,by omega⟩
    unfold mark
    rw [same]
termination_by (active N x).card
decreasing_by
  rw [active_minus]; exact Finset.card_erase_lt_of_mem mj

end Cube

theorem Records.tag_at {g : Cube T D hn N r O} (h : Records g C)
    (hi : On N i) (x : State) : (entry C i).tag (x (i-1)) (x i) (x (i+1)) = true ↔ g.mark x i 85 :=
  (h.tags _ (h.isOn.mpr hi) _ _ _).trans (g.mark_reduce hi x).symm

end
end Burnside253.Paths.Track
end

-- Burnside253/TransportRebase
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! # Rebase a marked cube without loss of sites

The second cube only needs to start at the specified vertex with the
same indexed marks. Neither equality of the two period tables nor any
compatibility of the choices made in constructing the cubes is assumed.
In particular no intermediate strip bound is required. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State Chain live entry swap swap_swap)
variable {m n k i N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B O Y : Config m} {p p' : ℕ → ℕ} {hn : 1 ≤ n} {x : State}
    {F : Roots (Fin m × Bool)}

def renameBits (x y : State) : State := fun i => swap (x i) (y i)

private theorem change_bit (x y : State) (i : ℕ) (b : Bool) :
    renameBits x (Function.update y i b) =
      Function.update (renameBits x y) i (swap (x i) b) := by
  funext j
  by_cases h : j = i
  · subst j; simp [renameBits]
  simp [renameBits,h]

theorem Ordered.reindex (o : Ordered F N p' A) (eq : ∀ i, On N i → p i = p' i) :
    Ordered F N p A :=
  ⟨fun i hi => by rw [eq _ hi];exact o.bar _ hi,o.lt,o.off⟩

theorem Step.reindex (e : Step T D hn N p' i A B) (hi : On N i)
    (eq : ∀ i, On N i → p i = p' i) : Step T D hn N p i A B := by
  refine ⟨by rw [eq _ hi];exact e.side,?_,?_,?_⟩
  · intro j hj lt; rw [eq _ hj];exact e.left j hj lt
  · intro j hj gt; rw [eq _ hj];exact e.right j hj gt
  · intro j hj near;rw [eq _ hj,eq _ hi];exact e.near j hj near

namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D hn N p' Y)

include f in
theorem rebase_period (base : g.v x = Y) (hi : On N i) : p i = p' i := by
  have a := (g.valid x).bar _ hi
  rw [base,← f.start] at a
  exact (a.inject ((f.valid zero).bar i hi) rfl).2

/-- All letters and all intervals, also at states which lie outside
the range of words used to initialize a cube. -/
theorem rebase (base : g.v x = Y) (y : State) :
    f.v y = g.v (renameBits x y) := by
  by_cases h : ∃ i, i ∈ active N y
  · obtain ⟨j,mj⟩ := h
    obtain ⟨hj,bit⟩ := mem_active.mp mj
    have per := fun i hi => g.rebase_period f base (i:=i) hi
    have smaller := rebase base (Function.update y j false)
    rw [change_bit] at smaller
    have e := (f.pair hj y).reindex hj per
    rw [← bit,Function.update_eq_self,smaller] at e
    have other := g.pair hj (renameBits x y)
    have old := (f.valid y).toOrdered.reindex per
    cases z : x j
    · have hxy : renameBits x y j = true := by simp [renameBits,z,bit]
      rw [← hxy,Function.update_eq_self] at other
      rw [z] at e
      exact e.unique other g.rules.selected old (g.valid _).toOrdered
    · have hxy : renameBits x y j = false := by simp [renameBits,z,bit,swap]
      rw [← hxy,Function.update_eq_self] at other
      rw [z] at e
      exact (other.undo e g.rules.selected (g.valid _).toOrdered old).symm
  · have none : ∀ i, On N i → y i = false := by
      intro j hj
      cases e : y j
      · rfl
      exact (h ⟨j,mem_active.mpr ⟨hj,e⟩⟩).elim
    rw [f.agree (y:=zero) none,f.start,← base]
    apply g.agree
    intro j hj
    rw [renameBits,none j hj]
    cases x j <;> rfl
termination_by (active N y).card
decreasing_by
  rw [active_minus]; exact Finset.card_erase_lt_of_mem mj

end Cube



namespace Records
variable {g : Cube T D hn N p O} {f : Cube T D hn N p' Y} {R S : Chain}

/-- The actual second cube realizes the relabeled chain. This makes
the transported priority a concrete, admissible priority on this cube. -/
theorem relabel (h : Records g R) (f : Cube T D hn N p' Y)
    (base : g.v x = Y) : Records f (Incoming.relabel R x) := by
  have on {j : ℕ} (hj : live (Incoming.relabel R x) j) : live R j := by
    simpa only [Descending.live,Incoming.relabel_length] using hj
  refine ⟨(Incoming.relabel_length ..).trans h.length,?_,?_,?_,?_⟩
  · intro j hj
    rw [Incoming.relabel_entry hj]
    exact (h.period j (on hj)).trans (g.rebase_period f base (h.isOn.mp (on hj)))
  · intro j hj l c r
    rw [Incoming.relabel_entry hj]
    change (entry R j).F (swap (x (j-1)) l) (swap (x j) c) (swap (x (j+1)) r) = _
    have hi := h.isOn.mp (on hj)
    have pos := hi.1
    rw [h.reading _ (on hj),Cube.w,Cube.w,g.rebase f base]
    have e := g.reduce hi (renameBits x (Cube.patch j l c r))
    have left : Cube.patch j l c r (j-1) = l := by simp [Cube.patch,show j-1 ≠ j by omega]
    have middle : Cube.patch j l c r j = c := by simp [Cube.patch]
    have right : Cube.patch j l c r (j+1) = r := by simp [Cube.patch,show j+1 ≠ j-1 by omega]
    unfold renameBits at e
    rw [left,middle,right] at e
    exact congrArg Nat.cast e.symm
  case refine_4 => intro j hj; rw [Incoming.relabel_entry hj];exact h.boost _ (on hj)
  intro j hj l c r
  rw [Incoming.relabel_entry hj]
  change (entry R j).tag (swap (x (j-1)) l) (swap (x j) c) (swap (x (j+1)) r) = true ↔ _
  have hi := h.isOn.mp (on hj)
  have pos := hi.1
  rw [h.tags _ (on hj)]
  have e := g.mark_reduce hi (renameBits x (Cube.patch j l c r))
  have left : Cube.patch j l c r (j-1) = l := by simp [Cube.patch,show j-1 ≠ j by omega]
  have middle : Cube.patch j l c r j = c := by simp [Cube.patch]
  have right : Cube.patch j l c r (j+1) = r := by simp [Cube.patch,show j+1 ≠ j-1 by omega]
  unfold renameBits at e
  rw [left,middle,right] at e
  rw [← e,Cube.mark,Cube.mark,g.rebase f base,g.rebase_period f base hi]
  rfl

/-- If the second chain is built with a separately chosen priority,
only the local tied rectangles have to respect the bit relabeling. -/
theorem solve_rebase (h : Records g R) (h' : Records f S) (base : g.v x = Y)
    (good : Incoming.Valid R n) (tie : Descending.Tie R S id x false) :
    f.v (Incoming.solve S n) = g.v (Incoming.solve R n) := by
  have transport := h.relabel f base
  have live' (j) (hj : live S j) : live (Incoming.relabel R x) j :=
    transport.isOn.mpr (h'.isOn.mp hj)
  have bits (j) (hj : live S j) :
      Incoming.solve S n j = swap (x j) (Incoming.solve R n j) := by
    apply Incoming.xor_chain good (h'.length.trans h.length.symm) _ _ _ _ tie hj
    · intro i hi
      rw [h'.period _ hi,← transport.period _ (live' i hi),Incoming.relabel_entry (live' i hi)]
      rfl
    · intro i hi l z r
      rw [h'.reading _ hi,← transport.reading _ (live' i hi),Incoming.relabel_entry (live' i hi)]
      rfl
    · intro i hi;rw [h'.boost _ hi,h.boost _ (by simpa only [Descending.live,Incoming.relabel_length] using live' i hi)]
    · intro i hi l z r
      apply Bool.eq_iff_iff.mpr
      rw [h'.tags _ hi,← transport.tags _ (live' i hi),Incoming.relabel_entry (live' i hi)]
      rfl
  rw [g.rebase f base]
  apply g.agree
  intro j hj
  rw [renameBits,bits _ (h'.isOn.mpr hj),swap_swap]

/-- Using the pulled-back priorities gives the same chosen word and
all the same marks without a separate tie hypothesis. -/
theorem solve_relabel (h : Records g R) (f : Cube T D hn N p' Y) (base : g.v x = Y)
    (good : Incoming.Valid R n) :
    f.v (Incoming.solve (Incoming.relabel R x) n) = g.v (Incoming.solve R n) :=
  h.solve_rebase (h.relabel f base) base good (Incoming.relabel_tie R x)

end Records
end Burnside253.Paths.Track
end

-- Burnside253/GapShield
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A second image in an open gap shields one side of its neighbour.
We put the turn at that end of the gap last and copy the entire first
reading, including its two blockers, across the common prefix. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Bar Span)
open FreeGroup (invRev)
open Descending (State)
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)}
    {A B O : Config m} {M K : Span}

theorem Valid.beside_mark {s : Finset ℕ} (h : Valid T hn N p s A) (hj : On N j)
    (no : i ∉ s) (near : j+1 = i ∨ i+1 = j) :
    Marked (nextRoots T hn) A.w (p j) (A.s j) 25 := by
  by_cases own : j ∈ s
  · apply Marked.of_long (h.bar j hj)
    have low := h.turned j hj own
    unfold debt at low
    rcases near with l|r
    · rw [l,ite_eq_right no] at low
      split at low <;> omega
    · rw [show j-1 = i by omega,ite_eq_right no] at low
      split at low <;> omega
  have mark := h.reserve.clean j hj own _ h.toOrdered
  have ge : 25 ≤ unpaid s j := by
    unfold unpaid
    rcases near with l|r
    · rw [l];by_cases h : j-1 ∈ s <;> simp [h,no]
    · rw [show j-1=i by omega];by_cases h : j+1 ∈ s <;> simp [h,no]
  obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le ge
  rw [eq] at mark
  exact mark.weaken

/-- A marker with one period missing can protect an adjacent mark
whenever the seam they share has short contact. -/
def Screen (F : Roots (Fin m × Bool)) (W : Wd m) (a : ℕ) (I J : Span) : Prop :=
  Marked F W a I 30 ∨ (Marked F W a I 25 ∧
    (I.contact J ≤ 2*a ∨ J.contact I ≤ 2*a))

theorem Screen.mark {X : Wd m} {a : ℕ} {I J : Span} (v : Screen F X a I J) :
    Marked F X a I 25 := by
  rcases v with h|h
  · exact Marked.weaken (d:=5) h
  · exact h.1

theorem Screen.mirror {X : Wd m} {a : ℕ} {I J : Span} (v : Screen (nextRoots T hn) X a I J)
    (rev : Bar (nextRoots T hn) (invRev X) a (I.reflect X.length))
    (hi : I.stop ≤ X.length) (hj : J.stop ≤ X.length) :
    Screen (nextRoots T hn) (invRev X) a (I.reflect X.length) (J.reflect X.length) := by
  rcases v with h|⟨h,c⟩
  · exact .inl (h.mirror (by decide) rev)
  refine .inr ⟨h.mirror (by decide) rev,?_⟩
  rw [Span.reflect_contact hj hi, Span.reflect_contact hi hj]
  exact c.symm

theorem Marked.shield {a b : ℕ} {X : Wd m} {I J : Span}
    (h : Marked F X a I 30) (left : Bar F X r M) (right : Bar F X b J)
    (lt : M.start < I.start) (gt : I.start < J.start) :
    21*a + M.contact I + I.contact J < I.width+11*a := by
  have middle : Bar F X a I := by
    have size := h.width
    obtain ⟨x,c,e,r,_⟩ := h
    exact Bar.of_long (by omega) c e r
  have e := left.order middle lt
  have f := middle.order right gt
  obtain ⟨_,y,cy,_,ry⟩ := left
  obtain ⟨_,z,cz,_,rz⟩ := right
  obtain ⟨x,cx,rfl,rx,u,l,h,clean⟩ := h
  have pos := x.pos
  have one : M.stop < u+10*x.p := by
    by_cases inter : I.start ≤ M.stop
    · have mt := rx.common ry.toReads (l:=I.start) (r:=M.stop) le_rfl lt.le e.le le_rfl
      have := mt.clean_left cx cy (ry.distinct rx lt e inter).symm l clean
      omega
    omega
  have two : u+20*x.p < J.start := by
    by_cases inter : J.start ≤ I.stop
    · have mt := rx.common rz.toReads (l:=J.start) (r:=I.stop) gt.le le_rfl le_rfl f.le
      have ck := (x.clean_mul u 30).mpr clean
      have := mt.clean_right cx cz (rx.distinct rz gt f inter) (by omega) ck
      omega
    omega
  unfold Span.contact
  unfold Span.stop at *
  omega

theorem Screen.shield {a b : ℕ} {X : Wd m} {I J : Span}
    (h : Screen F X a I M) (left : Bar F X r M) (right : Bar F X b J)
    (lt : M.start < I.start) (gt : I.start < J.start) :
    21*a + M.contact I + I.contact J < I.width+11*a := by
  rcases h with full|⟨thin,small⟩
  · exact full.shield left right lt gt
  have middle : Bar F X a I := by
    have size := thin.width
    obtain ⟨x,c,e,r,_⟩ := thin
    exact Bar.of_long (by omega) c e r
  have c := (middle.contact right gt).1
  have := thin.width
  rcases small with hit|hit
  · unfold Span.contact Span.stop at hit
    omega
  · omega

theorem Cube.restore29 (g : Cube T D hn N p O) (hi : On N i) (x : State) (j : ℕ) (ne : i ≠ j)
    (eq : g.w (Function.update x j false) i = g.w x i)
    (mark : g.mark (Function.update x j false) i 25) : g.mark x i 25 := by
  by_cases hj : On N j
  swap
  · have e : g.v (Function.update x j false) = g.v x := by
      apply g.agree
      intro u hu
      exact Function.update_of_ne (by rintro rfl;contradiction) ..
    unfold Cube.mark at *
    rwa [e] at mark
  cases bit : x j
  · rwa [←bit,Function.update_eq_self] at mark
  have step := g.pair hj x
  rw [←bit,Function.update_eq_self] at step
  have old := (g.valid (Function.update x j false)).bar _ hi
  have now := (g.valid x).bar _ hi
  rcases lt_or_gt_of_ne ne with lt|gt
  · have h := step.left _ hi lt
    exact Marked.copy_front mark now h.same (Marked.take_prefix h.full h.same)
      (by have := old.1;omega) eq.le
  · have h := step.right _ hi gt
    have rev := Marked.mirror mark (by decide) (old.mirror g.rules.selected)
    exact Marked.unmirror now (by decide)
      (rev.copy_front (now.mirror g.rules.selected) (Front.same h)
        (Marked.take_prefix (Front.full h) (Front.same h))
        (by rw [Span.width_reflect];have := old.1;omega) eq.le)

theorem Cube.restore30 (g : Cube T D hn N p O) (hi : On N i) (x : State) (j : ℕ) (ne : i ≠ j)
    (eq : g.w (Function.update x j false) i = g.w x i)
    (mark : g.mark (Function.update x j false) i 30) : g.mark x i 30 := by
  by_cases hj : On N j
  swap
  · have e : g.v (Function.update x j false) = g.v x := by
      apply g.agree
      intro u hu
      exact Function.update_of_ne (by rintro rfl;contradiction) ..
    unfold Cube.mark at *
    rwa [e] at mark
  cases bit : x j
  · rwa [←bit,Function.update_eq_self] at mark
  have step := g.pair hj x
  rw [←bit,Function.update_eq_self] at step
  have old := (g.valid (Function.update x j false)).bar _ hi
  have now := (g.valid x).bar _ hi
  rcases lt_or_gt_of_ne ne with lt|gt
  · have h := step.left _ hi lt
    exact Marked.copy_front mark now h.same (Marked.take_prefix h.full h.same)
      (by have := old.1;omega) eq.le
  · have h := step.right _ hi gt
    have rev := Marked.mirror mark (by decide) (old.mirror g.rules.selected)
    exact Marked.unmirror now (by decide)
      (rev.copy_front (now.mirror g.rules.selected) (Front.same h)
        (Marked.take_prefix (Front.full h) (Front.same h))
        (by rw [Span.width_reflect];have := old.1;omega) eq.le)

namespace GapShield
section
variable {X Y : Wd m} {I J J' : Span} {a b : ℕ}

/-- On the output side an intervening 31-period bar keeps the
entire target away from the edited part of the word. -/
theorem protected_screen_keep (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (guard : Bar (nextRoots T hn) Y a I)
    (target : Bar (nextRoots T hn) Y r M) (left : M.start < I.start)
    (right : I.start < J'.start) (big : Screen (nextRoots T hn) Y a I M) :
    Bar (nextRoots T hn) X r M ∧ M.start < J.start ∧
      (Marked (nextRoots T hn) Y r M 30 → Marked (nextRoots T hn) X r M 30) := by
  have joint := big.shield target (ed.bars sel hn).2 left right
  have early := target.order guard left
  have later := guard.order (ed.bars sel hn).2 right
  obtain ⟨L,U,R,c,S,P,G,Q,ready,corr,rfl,rfl,rfl,st,st',wd,wd'⟩ := ed
  obtain ⟨y,z,l,d,e,py,change,central,hc,_,_⟩ := ready.left_change_plus sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := guard
  obtain ⟨low,u,cu,rfl,run⟩ := target
  change I.stop < J'.start + J'.width at later
  rw [st',wd'] at later
  have large := ready.large
  have cut' := change.newCut
  have past : M.stop < l := by
    by_contra! bad
    have side := change.newSide.bound cx
      (read.restrict (a:=max I.start l) (b:=min I.stop d)
        (by omega) (max_le (le_min read.order (by omega)) (le_min (by omega) (by omega))) (by omega)) (by omega) (by omega)
    unfold Span.contact at joint
    rw [st'] at joint
    unfold Span.stop at *
    omega
  have back : SamePrefix (P++G++Q) (L++U++R) l := fun t ht => (change.same _ ht).symm
  have ov := (run.ordered_overlap read cu cx left early).2.1
  have cut := change.oldCut
  have bound := change.old.bound
  have ord := run.order
  have cl : Closed (nextRoots T hn) (L++U++R) M.start M.stop := by
    intro v b z cv rd le ge
    have := change.newRead.order
    have := change.newRead.bound
    have pre := (rd.restrict (a:=b) (b:=min z l) le_rfl (by omega) (by omega)).copy
      change.same (by omega) (by omega)
    have := low.2 cv pre le (by omega)
    omega
  refine ⟨⟨⟨low.1,cl⟩,u,cu,rfl,run.copy back (by omega) (by omega)⟩,by omega,?_⟩
  rintro ⟨x,cx,px,rx,tag⟩
  exact ⟨x,cx,px,rx.copy back (by omega) (by omega),tag⟩

theorem protected_keep (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (guard : Bar (nextRoots T hn) Y a I)
    (target : Bar (nextRoots T hn) Y r M) (left : M.start < I.start)
    (right : I.start < J'.start) (big : Marked (nextRoots T hn) Y a I 30) :
    Bar (nextRoots T hn) X r M ∧ M.start < J.start ∧
      (Marked (nextRoots T hn) Y r M 30 → Marked (nextRoots T hn) X r M 30) := by
  exact protected_screen_keep sel ed guard target left right (.inl big)

theorem protected_screen (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (guard : Bar (nextRoots T hn) Y a I)
    (target : Bar (nextRoots T hn) Y r M) (left : M.start < I.start)
    (right : I.start < J'.start) (big : Screen (nextRoots T hn) Y a I M) :
    Bar (nextRoots T hn) X r M ∧ M.start < J.start := by
  obtain ⟨a,b,_⟩ := protected_screen_keep sel ed guard target left right big
  exact ⟨a,b⟩

theorem protected_marked (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (guard : Bar (nextRoots T hn) Y a I)
    (target : Bar (nextRoots T hn) Y r M) (left : M.start < I.start)
    (right : I.start < J'.start) (big : Marked (nextRoots T hn) Y a I 30) :
    Bar (nextRoots T hn) X r M ∧ M.start < J.start := by
  obtain ⟨a,b,_⟩ := protected_keep sel ed guard target left right big
  exact ⟨a,b⟩

theorem protected_front (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (guard : Bar (nextRoots T hn) Y a I)
    (target : Bar (nextRoots T hn) Y r M) (left : M.start < I.start)
    (right : I.start < J'.start) (big : 31*a ≤ I.width) :
    Bar (nextRoots T hn) X r M ∧ M.start < J.start :=
  protected_marked sel ed guard target left right (Marked.of_long guard big)

theorem reflect_lt (h : Bar F X a I) (g : Bar F X b J) :
    (J.reflect X.length).start < (I.reflect X.length).start ↔ I.start < J.start := by
  have bound := g.bound
  simp only [Span.reflect]
  constructor
  · intro lt
    rcases lt_trichotomy I.start J.start with e|e|e
    · exact e
    · have := (h.inject g e).1
      subst I;omega
    · have := g.order h e
      omega
  · intro lt
    have := h.order g lt
    omega

end

theorem old_gap_left (va : Ordered (nextRoots T hn) N p A)
    (e : Step T D hn N p i A B) (hi : On N i)
    (gap : Gap N B j M) (ji : j < i) (same : K.start = M.start)
    (early : K.start < (A.s i).start) : Gap N A j K := by
  refine ⟨gap.le,?_,?_⟩
  · intro a ha aj
    rw [(e.left a ha (by omega)).same,same]
    exact gap.left a ha aj
  · intro a ha ja
    rcases lt_trichotomy a i with lt|rfl|gt
    · rw [(e.left a ha lt).same,same]
      exact gap.right a ha ja
    · exact early
    · exact early.trans (va.lt _ _ hi ha gt)

theorem old_gap_right (va : Ordered (nextRoots T hn) N p A)
    (vb : Ordered (nextRoots T hn) N p B) (e : Step T D hn N p i A B) (hi : On N i)
    (gap : Gap N B j M) (ij : i ≤ j)
    (old : Bar (nextRoots T hn) A.w r K) (nw : Bar (nextRoots T hn) B.w r M)
    (same : (K.reflect A.w.length).start = (M.reflect B.w.length).start)
    (later : (K.reflect A.w.length).start < ((A.s i).reflect A.w.length).start) :
    Gap N A j K := by
  have lt := (reflect_lt (va.bar i hi) old).mp later
  refine ⟨gap.le,?_,?_⟩
  · intro a ha aj
    rcases lt_trichotomy a i with ai|rfl|ia
    · exact (va.lt _ _ ha hi ai).trans lt
    · exact lt
    · apply (reflect_lt (va.bar a ha) old).mp
      rw [same,(e.right a ha ia).same]
      exact (reflect_lt (vb.bar a ha) nw).mpr (gap.left a ha aj)
  · intro a ha ja
    apply (reflect_lt old (va.bar a ha)).mp
    rw [same,(e.right a ha (by omega)).same]
    exact (reflect_lt nw (vb.bar a ha)).mpr (gap.right a ha ja)

end GapShield

namespace Cube
open GapShield
variable (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O)
    {x : State} {s : ℕ} {I J : Span}
include g ix

theorem gap_shield_left_exact
    (h : Bar (nextRoots T hn) (g.v x).w r I) (u : Bar (nextRoots T hn) (g.v x).w s J)
    (hi : Gap N (g.v x) j I) (hj : Gap N (g.v x) j J)
    (lt : I.start < J.start) (big : Marked (nextRoots T hn) (g.v x).w s J 30) :
    I.width ≤ (51+21*sideCount N (active N x) j)*r := by
  by_cases act : On N (j+1) ∧ j+1 ∈ active N x
  · have edge := g.pair act.1 x
    have bit := (mem_active.mp act.2).2
    rw [← bit,Function.update_eq_self] at edge
    obtain ⟨old,early⟩ := protected_marked g.rules.selected edge.side u h lt
      (hj.right _ act.1 (Nat.lt_succ_self j)) big
    have gap := old_gap_left (g.valid _).toOrdered edge act.1 hi (Nat.lt_succ_self j) rfl early
    have bound := ((g.reach _).coverage g.rules.selected ix.coverage).tight old gap
    simpa [adjacent,sideCount,active_minus] using bound
  · have bound := ((g.reach x).coverage g.rules.selected ix.coverage).tight h hi
    simpa only [adjacent,sideCount,ite_eq_right act,Nat.add_zero] using bound

theorem gap_shield_right_exact
    (h : Bar (nextRoots T hn) (g.v x).w r I) (u : Bar (nextRoots T hn) (g.v x).w s J)
    (hi : Gap N (g.v x) j I) (hj : Gap N (g.v x) j J)
    (lt : I.start < J.start) (big : Marked (nextRoots T hn) (g.v x).w r I 30) :
    J.width ≤ (51+21*sideCount N (active N x) (j+1))*s := by
  by_cases act : On N j ∧ j ∈ active N x
  · have edge := g.pair act.1 x
    have bit := (mem_active.mp act.2).2
    rw [← bit,Function.update_eq_self] at edge
    have left := (reflect_lt h u).mpr lt
    have right := (reflect_lt ((g.valid x).bar j act.1) h).mpr (hi.left _ act.1 le_rfl)
    obtain ⟨prev,later⟩ := protected_marked g.rules.selected (edge.side.mirror g.rules.selected)
      (h.mirror g.rules.selected) (u.mirror g.rules.selected) left right (big.mirror (by decide) (h.mirror g.rules.selected))
    let W := (g.v (Function.update x j false)).w
    let L := J.reflect (g.v x).w.length
    let K := L.reflect W.length
    have old : Bar (nextRoots T hn) W s K := by
      have rev := prev.mirror g.rules.selected
      rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at rev
      exact rev
    have rev : K.reflect W.length = L := by
      have bound := prev.bound
      rw [FreeGroup.invRev_length] at bound
      exact Span.refl_twice bound
    have gap := old_gap_right (g.valid _).toOrdered (g.valid _).toOrdered edge act.1 hj
      le_rfl old u (congrArg Span.start rev) (by rw [rev]; exact later)
    have bound := ((g.reach _).coverage g.rules.selected ix.coverage).tight old gap
    simpa [adjacent,sideCount,active_minus,K,L] using bound
  · have bound := ((g.reach x).coverage g.rules.selected ix.coverage).tight u hj
    simpa only [adjacent,sideCount,ite_eq_right act,Nat.zero_add] using bound

theorem gap_shield_left
    (h : Bar (nextRoots T hn) (g.v x).w r I) (u : Bar (nextRoots T hn) (g.v x).w s J)
    (hi : Gap N (g.v x) j I) (hj : Gap N (g.v x) j J)
    (lt : I.start < J.start) (big : Marked (nextRoots T hn) (g.v x).w s J 30) : I.width ≤ 74*r := by
  apply le_trans (g.gap_shield_left_exact ix h u hi hj lt big)
  exact Nat.mul_le_mul_right _ (by unfold sideCount;split <;> decide)

theorem gap_shield_right
    (h : Bar (nextRoots T hn) (g.v x).w r I) (u : Bar (nextRoots T hn) (g.v x).w s J)
    (hi : Gap N (g.v x) j I) (hj : Gap N (g.v x) j J)
    (lt : I.start < J.start) (big : Marked (nextRoots T hn) (g.v x).w r I 30) : J.width ≤ 74*s := by
  apply le_trans (g.gap_shield_right_exact ix h u hi hj lt big)
  exact Nat.mul_le_mul_right _ (by unfold sideCount;split <;> decide)

end Cube
end Burnside253.Paths.Track
end
