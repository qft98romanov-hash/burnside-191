module
public import Stage19
public import Stage30
public import Stage32
public import Stage38
public import Stage39
public import Stage41
public import Stage42
public import Stage43
public import Stage44

@[expose] public section

-- Burnside253/FastGrid207
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! For n ≥ 207 a residual fragment longer than 28 periods already
suffices to exclude the rigid case. The corresponding cutoff of 48
periods ensures that the shorter inherited side still has 11 copies. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

def GridParts207 (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (P W Q a U M V : Wd m) : Prop :=
  ∃ A B C, M=A++B++C ∧ NoRigid (nextRoots T one) A ∧
    NoRigid (nextRoots T one) B ∧ NoRigid (nextRoots T one) C ∧
    (A ≠ [] → ∃ D, P=U++D ∧ Fits (nextRoots T one).set 20 D) ∧
    (C ≠ [] → ∃ D, Q=D++V ∧ Fits (nextRoots T one).set 20 D) ∧
    (GridNarrow T M → n*a.length ≤ W.length + 51*a.length) ∧
    (W.length + 48*a.length < n*a.length →
      (∃ D, P=U++D ∧ Fits (nextRoots T one).set 20 D) ∧
      (∃ D, Q=D++V ∧ Fits (nextRoots T one).set 20 D) ∧
      Fits (nextRoots T one).set 20 A ∧ Fits (nextRoots T one).set 20 C ∧
      FracPower (invRev a) B ∧ 28*a.length < B.length)

def GridSpans207 (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (P W Q a X : Wd m) : Prop :=
  ∃ U M V, X = U++M++V ∧ U <+: P ∧ V <:+ Q ∧ Seam (nextRoots T one) U M V ∧
    GridParts207 T one P W Q a U M V

variable {d₁ d₂ d₃ e₁ e₂ e₃ S : Wd m} {D' : RankData m}
theorem grid_type207 (hn : 150 ≤ n)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (small : U.length ≤ n*a.length + 11*a.length)
    (hv : TurnCompl n a U V)
    (cut : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 P Q V L d₁ d₂ d₃ G e₁ e₂ e₃ R) :
    GridSpans207 T (by omega) P U Q a (T.can k (P++V++Q)) := by
  have pos : 1 ≤ n := by omega
  have sel : (withRoots T).Rel = Selection.nextRel T k := rfl
  have ld := grid_fit (one:=pos) (A:=d₃) ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
  have re := grid_fit (one:=pos) (A:=e₃) ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
  have res := cut.hres
  change (setData T (withRoots T)).can k _ = _ at res
  rw [setData_can_of_le T (withRoots T) le_rfl] at res
  refine ⟨L,d₃++G++e₃,R,by rw [res];simp only [List.append_assoc],
    ⟨_,cut.hL.symm⟩,⟨_,cut.hR.symm⟩,?_,d₃,G,e₃,rfl,
    NoRigid.side ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩,?_,
    NoRigid.side ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩,
    fun _ => ⟨d₁,cut.hL,grid_fit ⟨_,_,_,cut.triD,.inl rfl⟩⟩,
    fun _ => ⟨e₂,cut.hR,grid_fit ⟨_,_,_,cut.triE,.inr (.inl rfl)⟩⟩,?_,?_⟩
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
      exact SeamAt.of_three ld mid re
    have mid := (remainder pos sel rt pre small eq).infix sub
    rw [← nextRoots_eq T (withRoots T) pos sel] at mid
    exact SeamAt.of_three ld mid re
  · have sub : G <:+: V := ⟨d₂,e₁,cut.hv.symm⟩
    rcases hv with eq|eq
    · have pref : V <+: (List.replicate n (invRev a)).flatten :=
        ⟨invRev U,by rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,FreeGroup.invRev_invRev]⟩
      intro Z
      exact NoRigid.periodic (show invRev a ∈ (nextRoots T pos).set from rt.inverse le_rfl)
        ⟨n,sub.trans pref.isInfix⟩
    intro Z
    exact NoRigid.periodic (show a ∈ (nextRoots T pos).set from rt)
      ⟨i,sub.trans ((show V <:+ U from ⟨_,eq.symm⟩).isInfix.trans pre.isInfix)⟩
  swap
  · intro far
    rcases hv with eq|eq
    swap
    · rw [eq,List.length_append,length_flatten_replicate] at far
      omega
    have pref : V <+: (List.replicate n (invRev a)).flatten :=
      ⟨invRev U,by rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,FreeGroup.invRev_invRev]⟩
    have fr : FracPower (invRev a) V := ⟨n,pref.isInfix⟩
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
    exact ⟨⟨d₁,cut.hL,grid_fit ⟨_,_,_,cut.triD,.inl rfl⟩⟩,
      ⟨e₂,cut.hR,grid_fit ⟨_,_,_,cut.triE,.inr (.inl rfl)⟩⟩,
      ld,re,Sec72.fracPower_infix fr (List.infix_append_right.trans List.infix_append_left),
      by omega⟩
  intro narrow
  rcases hv with eq|eq
  · have pref : V <+: (List.replicate n (invRev a)).flatten :=
      ⟨invRev U,by rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,FreeGroup.invRev_invRev]⟩
    have fr : FracPower (invRev a) V := ⟨n,pref.isInfix⟩
    have l := grid_fit (one:=pos) (A:=d₂) ⟨_,_,_,cut.triD,.inr (.inl rfl)⟩
    have r := grid_fit (one:=pos) (A:=e₁) ⟨_,_,_,cut.triE,.inl rfl⟩
    rw [cut.hv] at fr
    have dl := l _ (rt.inverse le_rfl) _ (List.infix_refl _)
      (Sec72.fracPower_infix fr (List.infix_append_left.trans List.infix_append_left))
    have er := r _ (rt.inverse le_rfl) _ (List.infix_refl _)
      (Sec72.fracPower_infix fr List.infix_append_right)
    have mid := narrow _ (rt.inverse le_rfl) G
      (List.infix_append_right.trans List.infix_append_left)
      (Sec72.fracPower_infix fr (List.infix_append_right.trans List.infix_append_left))
    have len := congrArg List.length eq
    rw [List.length_append,FreeGroup.invRev_length,length_flatten_replicate,cut.hv,
      List.length_append,List.length_append] at len
    rw [FreeGroup.invRev_length] at dl er mid
    omega
  rw [eq,List.length_append,length_flatten_replicate]
  omega

theorem grid_turn207 (hn : 150 ≤ n)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (upper : U.length ≤ n*a.length+75*a.length)
    (hv : TurnCompl n a U V) :
    GridSpans207 T (by omega) P U Q a (T.can k (P++V++Q)) := by
  have pos : 1 ≤ n := by omega
  have sel : (withRoots T).Rel = Selection.nextRel T k := rfl
  have hp := rt.prim.length_pos
  by_cases cost : n*a.length ≤ U.length + 48*a.length
  · obtain ⟨X,B,Y,res,left,right,seam,H,J,K,s,d,e,f,l,r,b,_⟩ :=
      grid_turn hn rt can occ pre long upper hv
    exact ⟨X,B,Y,res,left,right,seam,H,J,K,s,d,e,f,l,r,b,fun bad => False.elim (by omega)⟩
  have high := Nat.mul_le_mul_right a.length hn
  have small : U.length ≤ n*a.length + 11*a.length := by omega
  have bad := lt_of_not_ge cost
  have eq : U++invRev V = (List.replicate n a).flatten := by
      rcases hv with eq|eq
      · exact eq
      rw [eq,List.length_append,length_flatten_replicate] at bad;omega
  have ready : Ready T (withRoots T) P U Q a (invRev V) :=
      ⟨can,rt,occ,eq,by omega,by omega⟩
  obtain ⟨X,B,Z,_,L,d₁,d₂,d₃,G,e₁,e₂,e₃,R,_,_,cut,_⟩ := ready.exists_corresponding sel
  rw [FreeGroup.invRev_invRev] at cut
  exact grid_type207 hn rt can occ pre long small hv cut

end Burnside253.Paths.Track
end

-- Burnside253/UnitQuiet
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k N K u a c : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v : ℕ → ℕ} {O Y : Config m} {A C : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {L U F X : Wd m}

/-- The comparison chart is only required to pass the zero test.
The fit is used on the shared prefix alone. -/
theorem Records.cush_sound_chart [Burnside253.Paths.Hub.Stable T] {M : ℕ} {q : ℕ → ℕ} {B : Chain} {O' : Config m}
    {f : Cube T (withRoots T) one M q O'} (h : Records g A)
    (ix : Index (nextRoots T one) N p O) [Forward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (lb : 191 ≤ n)
    (hf : Records f B) (iy : Index (nextRoots T one) M q O') [Forward iy L.length]
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
    (zero : Incoming.ZeroTest B n) (fit : Fits (nextRoots T one).set (n+44) L)
    (left : L <+: O'.w) (pre : L <+: O.w)
    (miss : ¬ ReachesLeft Y.w L F)
    (onA : On K a) (after : F.length + 21*v a ≤ (Y.s a).stop)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (room : (O.s u).start+42*p u ≤ L.length) :
    a < c → ¬ Descending.silent C a true := by
  intro upper
  have cu := last.2.1
  have width : Square.Rich (nextRoots T one) (g.v (Incoming.solve A n)).w (p u)
      ((g.v (Incoming.solve A n)).s u) := by
    rw [last.span (g.valid _).toOrdered l.pin_start ct.word,
      last.period (g.valid _).toOrdered l.pin_start ct.word,ct.word]
    exact il.rich45 cu
  have st : F.length ≤ ((g.v (Incoming.solve A n)).s u).start := by
    rw [last.2.2]
    have cross := ((l.pin_start.bar _ onA).contact (l.pin_start.bar _ cu)
      (il.strict onA cu upper).1).1
    unfold Square.Span.contact at cross
    omega
  have comparison : ChartOf T O'.w B := .make f iy hf tf
  obtain ⟨i,first,iu,wide,before⟩ := cushed_left_fixed h ix (by omega)
    (comparison.membership.mpr zero) left pre
    (by rw [ct.word];exact miss : ¬ ReachesLeft (g.v (Incoming.solve A n)).w L F)
    last.1 (by omega) width st
  have someHit : ∃ j, MatchSites N K (g.v (Incoming.solve A n)) Y i j := by
    rcases wide with rfl|wide
    · exact ⟨_,last⟩
    exact ct.hit_rich il first.1 wide
  obtain ⟨s,hit⟩ := someHit
  have bar := l.pin_start.bar a onA
  rw [← ct.word] at bar
  have sa := (il.le_start hit.2.1 onA).mpr
    (hit.2.2.symm.le.trans (before bar (by have := il.width_lower onA;omega) after))
  obtain ⟨Z,ex⟩ := pre
  obtain ⟨Q,ey⟩ := left
  have prop (j : ℕ) (lo : i ≤ j) (hi : j < u) :=
    h.viewer hf ix iy ex.symm ey.symm tg tf (by omega) zero first last.1 room lo hi
  have full (j : ℕ) (lo : i ≤ j) (hi : j ≤ u) :
      ∃ t, MatchSites N K (g.v (Incoming.solve A n)) Y j t := by
    rcases hi.eq_or_lt with eq|lt
    · subst j;exact ⟨_,last⟩
    exact ct.hit_shown il ⟨first.1.1.trans_le lo,lt.le.trans last.1.2⟩ (prop j lo lt).2.2
  have sound := fun j lo hi => (prop j lo hi).2.1
  have pair := ct.paired h hl
  have eq := Incoming.PrefixMatch.range_closed pair ct.order full sound
    le_rfl hit last le_rfl (by omega)
  have mid := Incoming.PrefixMatch.follow_closed pair ct.order full sound le_rfl hit
    (show i+(a-s) ≤ u by omega)
  rw [Nat.add_sub_of_le sa] at mid
  obtain ⟨z,nxt⟩ := full (i+(a-s)+1) (by omega) (by omega)
  exact (ct.sound h hl mid nxt (sound _ (by omega) (by omega))).2

theorem Records.cush_sound [Burnside253.Paths.Hub.Stable T] (h : Records g A)
    (ix : Index (nextRoots T one) N p O) [Forward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (lb : 191 ≤ n)
    (fixed : X ∈ Decided.fixedWords T) (left : L <+: X) (pre : L <+: O.w)
    (miss : ¬ ReachesLeft Y.w L F)
    (onA : On K a) (after : F.length + 21*v a ≤ (Y.s a).stop)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (room : (O.s u).start+42*p u ≤ L.length) :
    a < c → ¬ Descending.silent C a true := by
  have fit := (TailChart.fixed_strip (by omega) fixed).2.infix left.isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fit
  obtain ⟨N',q,Q,B,f,iy,word,hf,tf,front,zero⟩ := front_fixed one fixed
  haveI := front L.length
  rw [←word] at left
  exact h.cush_sound_chart ix tg ct il hl lb hf iy tf zero fit left pre miss
    onA after last room

open FreeGroup (invRev)

/-- Right-hand version. The reflected output list may be chosen
independently. The row bound is stated in its own indexing, while the matched site is given in the original list. -/
theorem Records.cush_sound_right [Burnside253.Paths.Hub.Stable T] {v' : ℕ → ℕ} {C' : Chain} {Y' : Config m}
    {l' : Cube T (withRoots T) one K v' Y'}
    (h : Records g A) (ix : Index (nextRoots T one) N p O) [back : Backward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (il' : Index (nextRoots T one) K v' Y') (hl' : Records l' C')
    (final : Reflected K v v' Y Y') (lb : 191 ≤ n)
    (fixed : invRev X ∈ Decided.fixedWords T) (right : L <:+ X) (suf : L <:+ O.w)
    (miss : ¬ ReachesRight Y.w L F)
    (onA : On K a) (after : F.length + 21*v' a ≤ (Y'.s a).stop)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (room : O.w.length - (O.s u).stop + 42*p u ≤ L.length) :
    a < K+1-c → ¬ Descending.silent C' a true := by
  have rev := final.word
  obtain ⟨q,Q,B,f,base,iz,hf,tf⟩ := g.reversed_chart ix (by omega)
  have old := base.word
  haveI : Forward iz (invRev L).length := by
    rw [FreeGroup.invRev_length]
    exact back.mirror base iz
  have out := h.reflect_output hf base tg tf
  have contact : Contact f l' (Incoming.solve B n) :=
    ⟨by rw [out.word,ct.word,rev]⟩
  have edge : MatchSites N K (f.v (Incoming.solve B n)) Y' (N+1-u) (K+1-c) := by
    refine ⟨last.1.reverse,last.2.1.reverse,?_⟩
    rw [out.start last.1,final.start last.2.1,last.span (g.valid _).toOrdered l.pin_start ct.word,
      ct.word]
  have absent : ¬ReachesLeft Y'.w (invRev L) (invRev F) := by
    rw [rev]
    rintro ⟨W,h₁,h₂,h₃⟩
    have a₁ := S71d.invRev_suffix_of_prefix h₁
    have a₂ := S71d.invRev_suffix_of_prefix h₂
    rw [FreeGroup.invRev_invRev] at a₁ a₂
    rw [FreeGroup.invRev_length] at h₃
    exact miss ⟨_,a₁,a₂,by rwa [FreeGroup.invRev_length]⟩
  exact hf.cush_sound iz tf contact il' hl' lb fixed (prefix_invRev_of_suffix right)
    (by rw [old];exact prefix_invRev_of_suffix suf) absent onA
    (by rwa [FreeGroup.invRev_length]) edge
    (by rw [base.start last.1,base.period _ last.1,FreeGroup.invRev_length];exact room)



end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W P Q : Wd m}

namespace Records
variable (h : Records g A)
    (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (lb : 191 ≤ n)
    (prep : Prepared T one L E R U M V Y.w) (word : O.w = U++M++V)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft Y.w L F) (mr : ¬ ReachesRight Y.w R G)
    (ss : CushBand T Y v K F.length G.length C t u 1)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr ss

set_option maxHeartbeats 1200000 in
/-- Four interior places suffice if the repeated sites are separated on both sides. -/
theorem no_silent_unit [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length]
    (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z))
    (mix : Mix T ∨ 211 ≤ n)
    (first : 1 < t) (last : u < K) (len : t+5 ≤ u)
    (large : ∀ j, t < j → j < u → 51*v j ≤ (Y.s j).width)
    (quiet : ∀ j, t ≤ j → j < u → Descending.silent C j true) : False := by
  have ml' : ¬ReachesLeft Y.w U F := by
    rintro ⟨D,d,q,e⟩
    exact ml ⟨D,d,q.trans prep.left,e⟩
  have mr' : ¬ReachesRight Y.w V G := by
    rintro ⟨D,d,q,e⟩
    exact mr ⟨D,d,q.trans prep.right,e⟩
  have valid (j) (lo : t-1 ≤ j) (hi : j ≤ u+1) : On K j := ⟨by omega,by omega⟩
  have fitL := (TailChart.fixed_strip (by omega) left).2.infix (prep.left.trans pre).isInfix
  have fitR := (TailChart.fixed_strip (by omega) right).2.infix (prep.right.trans suf).isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fitL fitR
  have cost := h.pin_contact ix tg mix (by omega) left right (prep.left.trans pre) (prep.right.trans suf) word
  apply ct.no_four_pay (t:=t-1) (u:=u+1) il ix word prep.seam cost fitL fitR (by omega) valid
  · intro i j hit lo hi
    have low : U.length < (O.s i).start+42*p i := by
      by_contra! room
      exact h.cush_sound ix tg ct il hl lb left (prep.left.trans pre)
        ⟨M++V,by rw [word,List.append_assoc]⟩ ml' ss.first.1 ss.first.2 hit room
        (by omega) (quiet _ le_rfl (by omega))
    have high : V.length < O.w.length-(O.s i).stop+42*p i := by
      by_contra! room
      obtain ⟨v',Y',C',l',base,il',hl',tl'⟩ := l.reversed_chart il (by omega)
      have sound := h.cush_sound_right ix tg ct il il' hl' base lb
        (fixed_rev146 (by omega) right) (prep.right.trans suf) ⟨U++M,word.symm⟩
        mr' ss.last.1.reverse (ss.before base) hit room (by omega)
      have refl := hl.reflect_loud hl' base (valid (u-1) (by omega) (by omega))
        (valid _ (by omega) (by omega))
      rw [Nat.sub_add_cancel (show 1 ≤ u by omega)] at refl
      exact refl.mp sound (quiet _ (by omega) (by omega))
    have bound := (g.pin_start.bar _ hit.1).bound
    rw [word,List.length_append,List.length_append] at bound high
    have width := ix.width_lower hit.1
    unfold Meets Square.Span.stop
    unfold Square.Span.stop at high bound
    omega
  intro j late early miss free
  obtain ⟨a,gap⟩ := (g.valid (Incoming.solve A n)).toOrdered.gap (M:=Y.s j)
    (fun i hi e => miss.2 i ⟨hi,miss.1,e⟩)
  have site : InCut N K (g.v (Incoming.solve A n)) Y a j := ⟨miss.1,gap⟩
  have prev := valid (j-1) (by omega) (by omega)
  have nxt := valid (j+1) (by omega) (by omega)
  obtain ⟨b,d,_,_,_,small⟩ := ct.free_turn il Stable.mix ix site (core _ (by omega) (by omega)) prev nxt free
  have live' := hl.isOn.mpr miss.1
  have pos := miss.1.1
  have back := Incoming.silent_reversed (hl.isOn.mpr prev)
    (by rw [Nat.sub_add_cancel pos];exact live')
  rw [Nat.sub_add_cancel pos] at back
  have left0 := hl.force_valid.toGood.quiet live' (back.mpr (quiet _ (by omega) (by omega)))
    d false b false
  have right0 := hl.force_valid.toGood.quiet live' (quiet j (by omega) (by omega))
    false false d false
  simp only [Descending.site,Bool.false_eq_true,↓reduceIte] at left0 right0
  have same := left0.trans right0
  rw [hl.reading _ live',hl.reading _ live'] at same
  have flat : (Y.s j).width < 51*v j := by
    rw [Int.ofNat_inj.mp same,Cube.base_patch,Cube.w,l.start] at small
    exact small
  exact (flat.not_ge (large _ (by omega) (by omega))).elim

#print axioms no_silent_unit
end Records
end Burnside253.Paths.Track
end

-- Burnside253/UnitInside
section
-- SPDX-License-Identifier: GPL-3.0-only





namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain silent)
variable {m n k N i j p s t u q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {v : ℕ → ℕ} {O : Config m} {C : Chain}
    {l : Cube T (withRoots T) one N v O}
    {L R P Q X Y W D a b c : Wd m} {I : Span}

theorem OpposedStrong.lane (opp : OpposedStrong T a) :
    ∃ c X Y, Selection.Root T k c ∧ FracPower c X ∧ FracPower (invRev c) Y ∧
      FracPower a X ∧ FracPower a Y ∧ 75*c.length < X.length ∧ 40*c.length < Y.length := by
  obtain ⟨c,X,Y,hc,gx,gy,fx,fy,l,r,total⟩ := opp
  by_cases long : 75*c.length < X.length
  · exact ⟨c,X,invRev Y,hc,gx,fracPower_invRev gy,fx,fy,long,by rw [FreeGroup.invRev_length];omega⟩
  exact ⟨invRev c,invRev Y,X,hc.inverse le_rfl,fracPower_invRev gy,
    by rwa [FreeGroup.invRev_invRev],fy,fx,by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega,
    by rw [FreeGroup.invRev_length];omega⟩

set_option maxHeartbeats 900000 in
private theorem unit_place {d : ℕ} (word : D=P++(List.replicate d a).flatten++Q) (copies : 10 ≤ d)
    (opp : OpposedStrong T a) (one : 1 ≤ n) (ha : NewFree T a) (old : D ∈ T.Can k)
    (low : P.length < s) (high : s+5*a.length < P.length+d*a.length) :
    ∃ q I, Bar (nextRoots T one) D q I ∧ 51*q ≤ I.width ∧
      s+a.length < I.start ∧ I.start < s+4*a.length ∧
      OpposedDoor T D I.stop (I.start+a.length) q := by
  obtain ⟨c,X,Y,hc,gx,gy,fx,fy,wide,long⟩ := opp.lane
  have hit : ten a <:+: D :=
    (TowerFull.pow_prefix_le (a:=a) copies).isInfix.trans
      (by rw [word];exact List.infix_append _ _ _)
  have short := splice_overlap one (D:=withRoots T) rfl ha.1 ha.2.2 old hit
      ((Selection.root_iff one).mpr hc) fx gx
  have pos : c.length < a.length := by omega
  have small := negative_blocks hc pos fy gy (by omega) fx gx
  obtain ⟨L,B,R,h,hl,hb,inside⟩ := word_frame (i:=s+2*a.length) (j:=s+4*a.length)
    word (by omega) (by omega) (by rw [length_flatten_replicate];omega)
  obtain ⟨phase,e⟩ := Sec72.eq_rotate_pow_of_frac (k:=2)
    (show FracPower a B from ⟨d,inside⟩) (by omega)
  obtain ⟨A,G,sub⟩ := pair_occurs (by rw [List.length_rotate];omega)
    (spinning (i:=phase) fx) (by rw [List.length_rotate];omega)
  have len := congrArg List.length sub
  simp only [List.length_append,length_flatten_replicate,List.length_rotate] at len
  have dec : D=(L++A)++X++(G++R) := by
    rw [h,e,←sub]
    simp only [List.append_assoc]
  obtain ⟨q,read⟩ := (frac_iff hc.prim (L++A) X (G++R)).mp gx
  rw [←dec,List.length_append] at read
  obtain ⟨l,r,ll,ur,run⟩ := Windows.maximal read
  have cut := clip_line hc pos fy gy (by omega) word
    (show FracPower a (List.replicate d a).flatten from ⟨d,List.infix_refl _⟩)
    run.toReads (by rw [length_flatten_replicate];omega)
  rw [length_flatten_replicate] at cut
  let I : Span := ⟨l,r-l⟩
  have length : 51*c.length ≤ I.width := by change _ ≤ r-l;omega
  have current : (nextRoots T one).family.current (lineOf c hc.prim q) := ⟨_,hc,q,rfl⟩
  have bar : Bar (nextRoots T one) D c.length I := by
    apply Square.Bar.of_long (p:=c.length) (by omega) current rfl
    change Run D _ l (l+(r-l))
    rw [Nat.add_sub_of_le (by omega : l≤r)]
    exact run
  refine ⟨_,I,bar,length,by change _ < l;omega,by change l < _;omega,?_⟩
  change OpposedDoor T D (l+(r-l)) (l+a.length) c.length
  rw [Nat.add_sub_of_le (by omega : l≤r)]
  exact OpposedDoor.from_read one hc pos fy gy (by omega) word run.toReads
    (by omega) (by omega) (by omega) (by omega)

end Burnside253.Paths.WindowTurn
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W P Q : Wd m}

namespace Records
variable (h : Records g A)
    (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (lb : 191 ≤ n)
    (prep : Prepared T one L E R U M V Y.w) (word : O.w = U++M++V)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft Y.w L F) (mr : ¬ ReachesRight Y.w R G)
    (ss : UnitSlice T Y v K F.length G.length C t u)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr ss

set_option maxHeartbeats 1200000 in
theorem no_unit_stride [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length]
    {l₀ u₀ d : ℕ}
    (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z))
    (mix : Mix T ∨ 211 ≤ n)
    (eq : Y.w = P++(List.replicate d W).flatten++Q) (copies : 10 ≤ d)
    (per : Incoming.Repeated C l₀ u₀ 1)
    (first : l₀ < t) (last : u < u₀) (len : t+5 ≤ u) (top : u₀ ≤ K)
    (lo : P.length < (Y.s t).start) (hi : (Y.s (t+5)).stop < P.length+d*W.length)
    (step : ∀ j, t ≤ j → j < u → (Y.s (j+1)).start = (Y.s j).start+W.length)
    (ha : NewFree T W) (opp : OpposedStrong T W) : False := by
  have old := (l.valid zero).can
  rw [l.start] at old
  have low := per.start
  have valid (j : ℕ) (lj : t ≤ j) (hj : j ≤ u) := (ss.range j ⟨lj,hj⟩).1
  have oneStep := step t le_rfl (by omega)
  have four : (Y.s (t+4)).start = (Y.s t).start+4*W.length := by
    have b : (Y.s (t+2)).start = (Y.s (t+1)).start+W.length := step (t+1) (by omega) (by omega)
    have c : (Y.s (t+3)).start = (Y.s (t+2)).start+W.length := step (t+2) (by omega) (by omega)
    have e : (Y.s (t+4)).start = (Y.s (t+3)).start+W.length := step (t+3) (by omega) (by omega)
    omega
  have five : (Y.s (t+5)).start = (Y.s (t+4)).start+W.length := step (t+4) (by omega) (by omega)
  unfold Square.Span.stop at hi
  obtain ⟨q,I,bar,wide,leftI,rightI,door⟩ := unit_place eq copies opp one ha old lo (by omega)
  obtain ⟨j,oj,sj,pj⟩ := il.essential
    (rich_iff_mark.mpr (Marked.of_long bar (by omega))) (.inl (Marked.of_long bar (by omega)))
  have lj : t+1 < j := by
    by_contra! le
    have := (il.le_start oj (valid (t+1) (by omega) (by omega))).mp le
    rw [sj] at this
    omega
  have uj : j < t+4 := by
    by_contra! le
    have := (il.le_start (valid (t+4) (by omega) (by omega)) oj).mp le
    rw [sj] at this
    omega
  rw [←sj,←pj] at wide
  rw [←sj,←step j (by omega) (by omega)] at door
  have quiet := door.silent hl oj (valid _ (by omega) (by omega)) le_rfl le_rfl
  have same (b : ℕ) (lb : t ≤ b) (hb : b ≤ u) :
      (Y.s b).width = (Y.s t).width ∧ v b = v t := by
    induction b,lb using Nat.le_induction with
    | base => exact ⟨rfl,rfl⟩
    | succ b a ih =>
      obtain ⟨_,w,p⟩ := ss.move b a hb
      obtain ⟨w',p'⟩ := ih (by omega)
      exact ⟨w.trans w',p.trans p'⟩
  obtain ⟨wj,vj⟩ := same j (by omega) (by omega)
  rw [wj,vj] at wide
  apply h.no_silent_unit ix tg ct il hl tl lb prep word left right pre suf ml mr ss.toCushBand core mix
    (by omega) (by omega) len
  · intro z lz hz
    obtain ⟨w,p⟩ := same z lz.le hz.le
    rwa [w,p]
  intro e le he
  by_contra bad
  exact per.one_loud ⟨e,by omega,by omega,bad⟩ (by omega) (by omega) quiet

theorem no_unit7 [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length]
    {l₀ u₀ : ℕ}
    (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z))
    (mix : Mix T ∨ 211 ≤ n)
    (eq : Y.w = P++ten W++Q) (shift : StrictShift Y v K P.length W.length l₀ u₀ 1)
    (first : l₀ < t) (last : u < u₀) (len : t+5 ≤ u)
    (ha : NewFree T W) (opp : OpposedStrong T W) : False := by
  exact h.no_unit_stride (d:=10) (P:=P) (W:=W) (Q:=Q)
    ix tg ct il hl tl lb prep word left right pre suf ml mr ss core mix eq le_rfl
    (shift.block eq hl tl) first last len shift.last.1.2
    (shift.range t ⟨by omega,by omega⟩).2.1 (shift.range (t+5) ⟨by omega,by omega⟩).2.2
    (fun j lj hj => (shift.move j (by omega) (by omega)).1) ha opp

#print axioms no_unit7
end Records
end Burnside253.Paths.Track
end

-- Burnside253/CapThin
section
-- SPDX-License-Identifier: GPL-3.0-only







namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W P Q : Wd m}

theorem Prepared.reject_cap_thin [Burnside253.Paths.Hub.Stable T] (mix : Mix T ∨ 211 ≤ n)
    {D : Wd m} {I : Square.Span} {q : ℕ}
    (prep : Prepared T one L E R U M V D)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft D L F) (mr : ¬ ReachesRight D R G)
    (room : F.length+8*W.length+G.length ≤ D.length)
    (eq : D = P++ten W++Q) (ha : NewFree T W)
    (structured : SplitCenter (nextRoots T one) M)
    (ri : Square.Rich (nextRoots T one) D q I)
    (maximal : ∀ z J, Square.Rich (nextRoots T one) D z J → Orbit.inner P.length W.length J → z ≤ q)
    (start : I.start = P.length+1)
    (under : I.start+21*q ≤ F.length)
    (above : F.length+21*q ≤ I.stop+W.length)
    (held : I.stop < P.length+W.length) : False := by
  have fl := (show Computed T D D from prep.fixed).input (by omega)
  obtain ⟨K,v,Y,C,l,il,ey,hl,tl,atlas⟩ := Orbit.chart (by omega) fl ha eq
  rw [←ey] at prep ml mr eq room ri maximal
  have ph := Orbit.top ri (show Orbit.inner P.length W.length I from ⟨by omega,by omega⟩) maximal
  obtain ⟨i,site,si,vi⟩ := atlas.find ri ⟨by omega,by omega⟩ ph
  obtain ⟨t,u,r,rfl,ss,core⟩ := atlas.anchored site (si ▸ start)
  rw [←si,←vi] at under above
  rw [←si] at held
  obtain ⟨b,lo,hi,front,rear⟩ := ss.blocks_anchored il under above held room
  have hr := ss.pos
  have band := CushBand.cut (F:=F) (G:=G) (t:=b) (u:=b+8*r-1) ss hl tl eq
    lo.le (by omega) hi.le front rear
  obtain ⟨N,p,O,A,g,ix,word,h,tg,fw,bw,out⟩ := flex_ends one prep.output
    (show U.length+V.length ≤ (U++M++V).length by simp only [List.length_append];omega)
  have ct : Contact g l (Incoming.solve A n) := ⟨out⟩
  by_cases single : r=1
  · subst r
    have slice : UnitSlice T Y v K F.length G.length C b (b+8*1-1) := by
      refine ⟨band,fun j hj => ⟨band.on j hj.1 hj.2,trivial⟩,?_⟩
      intro j lj hj
      exact ⟨trivial,(ss.move j (by omega) (by omega)).2⟩
    exact h.no_unit ix tg ct il hl tl lb prep word left right pre suf ml mr slice
      (fun z l e => core z (by omega) (by omega)) mix eq ss lo hi (by omega) structured
  rcases lt_or_ge r 3 with small|large
  · exact h.no_dual ix tg ct il hl tl lb prep word left right pre suf ml mr band
      (fun z l e => core z (by omega) (by omega)) mix eq ss lo hi (by omega) (by omega)
  exact h.absent_cushion ix tg ct il hl tl lb prep word left right pre suf ml mr band
    (fun z l e => core z (by omega) (by omega)) mix (by omega) (by omega)

#print axioms Prepared.reject_cap_thin

theorem Prepared.reject_cap_opposed [Burnside253.Paths.Hub.Stable T] (mix : Mix T ∨ 211 ≤ n)
    {D : Wd m} {I : Square.Span} {q : ℕ}
    (prep : Prepared T one L E R U M V D)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft D L F) (mr : ¬ ReachesRight D R G)
    (room : F.length+7*W.length+G.length ≤ D.length)
    (eq : D = P++ten W++Q) (ha : NewFree T W)
    (opp : OpposedStrong T W)
    (ri : Square.Rich (nextRoots T one) D q I)
    (maximal : ∀ z J, Square.Rich (nextRoots T one) D z J → Orbit.inner P.length W.length J → z ≤ q)
    (start : I.start = P.length+1)
    (under : I.start+21*q ≤ F.length)
    (above : F.length+21*q ≤ I.stop+W.length)
    (held : I.stop < P.length+W.length) : False := by
  have fl := (show Computed T D D from prep.fixed).input (by omega)
  obtain ⟨K,v,Y,C,l,il,ey,hl,tl,atlas⟩ := Orbit.chart (by omega) fl ha eq
  rw [←ey] at prep ml mr eq room ri maximal
  have ph := Orbit.top ri (show Orbit.inner P.length W.length I from ⟨by omega,by omega⟩) maximal
  obtain ⟨i,site,si,vi⟩ := atlas.find ri ⟨by omega,by omega⟩ ph
  obtain ⟨t,u,r,rfl,ss,core⟩ := atlas.anchored site (si ▸ start)
  rw [←si,←vi] at under above
  rw [←si] at held
  obtain ⟨b,lo,hi,front,rear⟩ := ss.blocks_seven il under above held room
  have hr := ss.pos
  have band := CushBand.cut (F:=F) (G:=G) (t:=b) (u:=b+7*r-1) ss hl tl eq
    lo.le (by omega) hi.le front rear
  obtain ⟨N,p,O,A,g,ix,word,h,tg,fw,bw,out⟩ := flex_ends one prep.output
    (show U.length+V.length ≤ (U++M++V).length by simp only [List.length_append];omega)
  have ct : Contact g l (Incoming.solve A n) := ⟨out⟩
  by_cases single : r=1
  · subst r
    have slice : UnitSlice T Y v K F.length G.length C b (b+7*1-1) := by
      refine ⟨band,fun j hj => ⟨band.on j hj.1 hj.2,trivial⟩,?_⟩
      intro j lj hj
      exact ⟨trivial,(ss.move j (by omega) (by omega)).2⟩
    exact h.no_unit7 ix tg ct il hl tl lb prep word left right pre suf ml mr slice
      (fun z l e => core z (by omega) (by omega)) mix eq ss lo hi (by omega) ha opp
  rcases lt_or_ge r 3 with small|large
  · exact h.no_dual7 ix tg ct il hl tl lb prep word left right pre suf ml mr band
      (fun z l e => core z (by omega) (by omega)) mix eq ss lo hi (by omega) (by omega) ha (.inr opp)
  exact h.no_many7 ix tg ct il hl tl lb prep word left right pre suf ml mr band
    (fun z l e => core z (by omega) (by omega)) mix eq ss lo hi (by omega) large

#print axioms Prepared.reject_cap_opposed

end Burnside253.Paths.Track
end

-- Burnside253/SoftDual
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! Two grids in opposite orientations. Exact complementarity
uses the strict inequality at the left endpoint of a cell. -/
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

structure Opposed (H H' : Grid) (L : ℕ) : Prop where
  size : H.size = H'.size
  at_pair : ∀ u v, u+v+1 = H.size → H.lo u + H'.hi v = L ∧ H.hi u + H'.lo v = L

namespace Opposed

theorem symm (a : Opposed H H' L) : Opposed H' H L := by
  refine ⟨a.size.symm,?_⟩
  intro u v uv
  have eq := a.size
  obtain ⟨l,r⟩ := a.at_pair v u (by omega)
  exact ⟨by omega,by omega⟩

theorem complement (a : Opposed H H' L) (fit : c ≤ L) :
    H.ends (L-c) + H'.starts c = H.size := by
  have size := a.size
  have h₁ : H.ends (L-c) ≤ H.size := min_le_left .. 
  have h₂ : H'.starts c ≤ H'.size := min_le_left ..
  rcases lt_trichotomy (H.ends (L-c)+H'.starts c) H.size with lt|eq|gt
  · let v := H.size-(H.ends (L-c)+1)
    have spec : H.ends (L-c)+v+1 = H.size := by unfold v;omega
    have e := (a.at_pair _ _ spec).2
    have h : H'.lo v < c := by
      by_contra! bad
      exact Nat.lt_irrefl _ ((H.ends_spec (b:=L-c)).mpr ⟨by omega,by omega⟩)
    have := H'.starts_spec.mpr ⟨show v < H'.size by omega,h⟩
    omega
  · exact eq
  let u := H.ends (L-c)-1
  let v := H.size-H.ends (L-c)
  have e := (a.at_pair u v (by unfold u v;omega)).2
  have l := (H.ends_spec.mp (show u < H.ends (L-c) by unfold u;omega)).2
  have r := (H'.starts_spec.mp (show v < H'.starts c by unfold v;omega)).2
  omega

theorem middle (a : Opposed H H' L) (fit : d ≤ L) :
    H.whole c (L-d) = H.size - (H.starts c + H'.starts d) := by
  have := a.complement fit
  unfold Grid.whole;omega

end Opposed

theorem opposed_sheet (mark : CyclicMark T one W a P Q i) (eq : X = F++ten W++G) :
    Opposed (mark.sheet F.length) (mark.rev.sheet (invRev G).length) X.length := by
  obtain ⟨_,sum,turn,_⟩ := Terminal.back_spec mark.phase mark.mark_pos mark.mark_fit
  have len : X.length = F.length+10*W.length+G.length := by
    rw [eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  constructor
  · simp only [CyclicMark.sheet,Terminal.grid,FreeGroup.invRev_length,turn]
  intro u v uv
  change u+v+1 = 9+delta i W.length P.length at uv
  rw [show 8+delta i W.length P.length=u+v by omega,Nat.add_mul] at sum
  simp only [CyclicMark.sheet,Terminal.grid,Grid.hi,Grid.lo,FreeGroup.invRev_length]
  constructor <;> omega

theorem sheet_zero (mark : CyclicMark T one W a P Q i) (q : ℕ) :
    (mark.sheet q).starts q = 0 := by
  by_contra! bad
  have h := ((mark.sheet q).starts_spec.mp (Nat.pos_of_ne_zero bad)).2
  change q+i+0*W.length < q at h
  omega

theorem sheet_whole (mark : CyclicMark T one W a P Q i) (q u : ℕ) :
    (mark.sheet q).whole q u = (mark.sheet q).ends u := by
  rw [Grid.whole,sheet_zero,Nat.sub_zero]

theorem GridSlice.reduce_end (sl : GridSlice U V c π d) (low : c ≤ e) (high : e ≤ d) :
    GridSlice U V c π e :=
  ⟨low,high.trans sl.bound,le_trans (by omega) sl.oldBound,fun t ht => sl.copy t (by omega)⟩

theorem GridSlice.reflect (sl : GridSlice U V c π d) :
    GridSlice (invRev U) (invRev V) (V.length-d) (U.length-(π+(d-c))) (V.length-c) := by
  have fit := sl.oldBound
  have ord := sl.order
  have cap := sl.bound
  refine ⟨by omega,by rw [FreeGroup.invRev_length];omega,by rw [FreeGroup.invRev_length];omega,?_⟩
  intro h ht
  have e := sl.copy (d-c-1-h) (by omega)
  unfold invRev
  rw [List.getElem?_reverse (by rw [List.length_map];omega),
    List.getElem?_reverse (by rw [List.length_map];omega),List.getElem?_map,List.getElem?_map,
    List.length_map,List.length_map,
    show U.length-1-(U.length-(π+(d-c))+h)=π+(d-c-1-h) by omega,
    show V.length-1-(V.length-d+h)=c+(d-c-1-h) by omega,e]

theorem GridSlice.merge (left : GridSlice U V c π r) (right : GridSlice U V l s d)
    (cross : l ≤ r) (off : π+l = s+c) (cl : c ≤ l) :
    GridSlice U V c π d := by
  have ord := right.order
  have bound := right.oldBound
  refine ⟨by omega,right.bound,by omega,?_⟩
  intro t ht
  by_cases hit : c+t < r
  · exact left.copy _ (by omega)
  have h := right.copy (c+t-l) (by omega)
  rwa [show s+(c+t-l) = π+t by omega,show l+(c+t-l)=c+t by omega] at h

theorem GridSlice.sew (left : GridSlice U V c π r)
    (right : GridSlice (invRev U) (invRev V) c' π' (V.length-l))
    (ord : c ≤ l) (edge : l ≤ r)
    (align : π + (V.length-c') = U.length-π'+c) (ok : π' ≤ U.length) :
    GridSlice U V c π (V.length-c') := by
  have cap := left.bound
  have old := right.oldBound
  have high := right.order
  have back := right.reflect
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_invRev,FreeGroup.invRev_length,
    FreeGroup.invRev_length,show V.length-(V.length-l) = l by omega] at back
  exact left.merge back edge (by omega) ord

end Burnside253.Paths.Track
end

-- Burnside253/SoftFrame
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A reflected cut has the same four intervening marks. Boundary
positions are kept in the original words, including the empty arm. -/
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

theorem Opposed.count (opp : Opposed H H' L) (left : l ≤ L) (right : r ≤ L) :
    H'.whole (L-r) (L-l) = H.whole l r := by
  have e := opp.symm.complement left
  have f := opp.complement (show L-r ≤ L by omega)
  rw [show L-(L-r)=r by omega] at f
  have := opp.size
  unfold Grid.whole;omega

structure MarkFrame (g : Cube T (withRoots T) one N p O) (x : State)
    (mark : CyclicMark T one W a P Q i) (F G : Wd m) (j l r s : ℕ) : Prop where
  eq : (g.v x).w = F++ten W++G
  index : j ≤ N
  order : l ≤ r
  low : F.length ≤ l
  high : r ≤ F.length+10*W.length
  copy : StrongCopy g x j l (r-l) s
  count : 4 ≤ (mark.sheet F.length).whole l r
  left : ∃ u v, ClearGate (nextRoots T one) (g.v x).w u v ∧ v ≤ l ∧
    ∀ z ∈ active N x, z ≤ j → ((g.v x).s z).start ≤ F.length ∧ ((g.v x).s z).stop ≤ u
  right : ∃ u v, ClearGate (nextRoots T one) (g.v x).w u v ∧ r ≤ u ∧
    ∀ z ∈ active N x, j < z → F.length+10*W.length ≤ ((g.v x).s z).stop ∧
      v ≤ ((g.v x).s z).start

theorem MarkFrame.length (h : MarkFrame g x mark F G j l r s) :
    (g.v x).w.length = F.length+10*W.length+G.length := by
  rw [h.eq,List.length_append,List.length_append,ten,length_flatten_replicate]

theorem MarkFrame.mirror {y : State} (h : MarkFrame g x mark F G j l r s)
    (f : Cube T (withRoots T) one N p' O') (base : Reflected N p p' O O')
    (bits : ∀ u, On N u → y (N+1-u) = x u) :
    MarkFrame f y mark.rev (invRev G) (invRev F) (N-j)
      ((g.v x).w.length-r) ((g.v x).w.length-l) (O.w.length-(s+(r-l))) := by
  have len := h.length
  have low := h.low
  have high := h.high
  have ord := h.order
  have view := g.reflect_from f base bits
  have cp := h.copy.mirror f base bits h.index
  rw [Nat.add_sub_of_le ord] at cp
  have act (z : ℕ) (hz : z ∈ active N y) : N+1-z ∈ active N x := by
    obtain ⟨on,bit⟩ := mem_active.mp hz
    apply mem_active.mpr
    refine ⟨on.reverse,?_⟩
    rwa [←bits _ on.reverse,show N+1-(N+1-z) = z by have := on.2;omega]
  refine ⟨?_,by omega,by omega,by rw [FreeGroup.invRev_length];omega,
    by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega,?_,?_,?_,?_⟩
  · simp only [view.word,h.eq,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  · rwa [show (g.v x).w.length-l-((g.v x).w.length-r)=r-l by omega]
  · rw [(opposed_sheet mark h.eq).count (by omega) (by omega)]
    exact h.count
  · obtain ⟨u,v,gate,le,late⟩ := h.right
    refine ⟨(g.v x).w.length-v,(g.v x).w.length-u,by rw [view.word];exact gate.mirror,by omega,?_⟩
    intro z hz zj
    have on := (mem_active.mp hz).1
    obtain ⟨endp,start⟩ := late _ (act _ hz) (by have := h.index;omega)
    have e := view.start on.reverse
    have a' := view.stop on.reverse ((g.valid _).bar _ on.reverse).bound
    rw [show N+1-(N+1-z)=z by have := on.2;omega] at e a'
    rw [e,a',FreeGroup.invRev_length]
    constructor <;> omega
  obtain ⟨u,v,gate,le,early⟩ := h.left
  refine ⟨(g.v x).w.length-v,(g.v x).w.length-u,by rw [view.word];exact gate.mirror,by omega,?_⟩
  intro z hz zj
  have on := (mem_active.mp hz).1
  obtain ⟨endp,start⟩ := early _ (act _ hz) (by have := on.2;omega)
  have e := view.start on.reverse
  have a' := view.stop on.reverse ((g.valid _).bar _ on.reverse).bound
  rw [show N+1-(N+1-z)=z by have := on.2;omega] at e a'
  rw [e,a',FreeGroup.invRev_length,FreeGroup.invRev_length]
  constructor <;> omega

end Burnside253.Paths.Track
end

-- Burnside253/SoftMargin
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A left margin is specified by the visible endpoint c in the target
and its position π in the source. The first case has an actual
output side, the second case begins on the window boundary. -/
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

/-- The actual active site and the single turn before the visible arm.
On a full end b is the actual outer cut, truncated at q. -/
def Registered (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (D R : Wd m) (q c π b : ℕ) : Prop :=
  ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m) (A : Chain) (g : Cube T (withRoots T) one N p O),
    let Y := g.v (Incoming.solve A n)
    O.w=D ∧ Y.w=R ∧ ∃ ix : Index (nextRoots T one) N p O, Directed ix ∧ Records g A ∧
    (∀ j, live A j → (entry A j).tie = g.priority listCode j) ∧
    ∃ z ∈ active N (Incoming.solve A n), ∃ f u s v,
      LeftFace T one O Y z f u s v ∧
      ExactFace T (withRoots T) one O Y (g.v (Cube.patch z false true false)) z (p z) f u s v ∧
      (Y.s z).stop ≤ v ∧ u ≤ c ∧ s+(c-u)=π ∧
      (q < c → u=c ∧ s=π ∧ b=max q f)

def FullMargin (mark : CyclicMark T one W a P Q i)
    (F X U O Y : Wd m) (c π : ℕ) : Prop :=
  ∃ f, F.length ≤ f ∧ f ≤ c ∧ Registered T one O Y F.length c π f ∧
    endOK i W.length P.length a.length (f-F.length) ∧
    Geometry.Side (nextRoots T one).family Y f c ∧
    U.length < mark.cellEnd F.length c π 2 ∧
    (mark.pinEnd F.length c π ≤ U.length → ArmReader T one X U) ∧
    (∀ d, U.length = π+(d-c) →
      (mark.sheet F.length).ends d = (mark.sheet F.length).ends f + 4 →
        Donor T one X U c π d (mark.sheet F.length))

structure Margin (mark : CyclicMark T one W a P Q i)
    (F X U O Y : Wd m) (l r s c π : ℕ) : Prop where
  low : F.length ≤ c
  edge : c ≤ l
  shift : π+l = s+c
  slice : GridSlice O Y c π r
  wall : c = F.length ∨ Far T one (invRev O) (O.length-π)
  kind : FullMargin mark F X U O Y c π ∨
    (c = F.length ∧ (π < U.length → ∀ b, Registered T one O Y F.length c π b) ∧ (U.length ≤ π ∨
      PairClear (nextRoots T one) O π U.length (eitherMark (nextRoots T one) O X)))

theorem GridSlice.grow_head (copy : ClearCopy O Y (active N x) j l (r-l) s)
    (no : ∀ u ∈ active N x, j < u) (early : c ≤ l) (le : l ≤ r) :
    GridSlice O.w Y.w c c r := by
  have e := copy.prefix_same no
  have a := copy.first no
  have fit := copy.bound
  have old := copy.oldBound
  refine ⟨by omega,by omega,by omega,?_⟩
  intro t ht
  rw [← List.getElem?_take_of_lt (show c+t < s+(r-l)+1 by omega),←e,
    List.getElem?_take_of_lt (by omega)]

theorem LeftFace.wall (h : LeftFace T one O Y j f c π d)
    (bar : Bar (nextRoots T one) O.w u (O.s j)) :
    Far T one (invRev O.w) (O.w.length-π) := by
  have old := h.old
  have fit := h.oldBound
  have ord := h.order
  refine ⟨_,_,bar.mirror (D:=withRoots T) rfl,?_,?_⟩
  · change _ ≤ O.w.length-(O.s j).stop
    omega
  simp only [FreeGroup.invRev_invRev,FreeGroup.invRev_length,Span.reflect]
  rw [show O.w.length-(O.w.length-(O.s j).stop)=(O.s j).stop by omega,
    show O.w.length-(O.w.length-π)=π by omega]
  exact h.absorbed

end Burnside253.Paths.Track
end

-- Burnside253/SoftTally
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Count starts at each end, including a cut through a mark. -/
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

abbrev plain (Z : Wd m) : Config m := ⟨Z,fun _ => ⟨0,0⟩⟩

structure Estimate (H : Grid) (c d b : ℕ) (quiet : Prop) : Prop where
  base : H.starts c ≤ H.ends b + 2
  cap : H.ends d ≤ H.ends b + 4
  small : quiet → H.ends d ≤ H.ends b + 2

def EdgeAccount (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X U D Z : Wd m) (H : Grid) (q c π L d b : ℕ) : Prop :=
  (q ≤ b ∧ b ≤ c ∧ Geometry.Side (nextRoots T one).family Z b c ∧
    H.ends d ≤ H.starts c+2 ∧ (¬ArmReader T one X U → H.ends d ≤ H.starts c)) ∨
  (c=q ∧ (d < L → ¬ArmReader T one X U → H.ends d = H.ends b+2 →
    ∀ l r, eitherMark (nextRoots T one) D X l r →
      r ≤ π+(H.lo (H.ends d-1)-c) ∨ π+(H.hi (H.ends d-1)-c) ≤ l))

structure Tally (mark : CyclicMark T one W a P Q i)
    (F X U D Z : Wd m) (c π L d b : ℕ) : Prop where
  edge : d = min L (c+(U.length-π))
  terminal : endOK i W.length P.length a.length (b-F.length)
  donate : d < L → (mark.sheet F.length).ends d = (mark.sheet F.length).ends b + 4 →
    Donor T one X U c π d (mark.sheet F.length)
  registered : π < U.length → Registered T one D Z F.length c π b
  account : EdgeAccount T one X U D Z (mark.sheet F.length) F.length c π L d b
  result : Estimate (mark.sheet F.length) c d b (d < L ∧ ¬ArmReader T one X U)

theorem soft_base (mark : CyclicMark T one W a P Q i)
    (eq : Z = F++ten W++G) (side : Geometry.Side (nextRoots T one).family Z f c)
    (bound : c ≤ F.length+10*W.length) :
    (mark.sheet F.length).starts c ≤ (mark.sheet F.length).ends f+2 := by
  let H := mark.sheet F.length
  have thin := H.starts_le_ends_add_one c
  have cut := H.starts_le_ends_add_one f
  by_contra! bad
  change H.ends f+2 < H.starts c at bad
  have h := (H.contains_iff (a:=f) (b:=c) (i:=H.starts f)).mpr ⟨le_rfl,by omega⟩
  have gate := mark.mark_gate (r:=H.starts f) eq (h.2.2.trans bound)
  have stop := face_before side gate h.2.1
  have width : 10*a.length ≤ H.width := mark.start
  have full := h.2.2
  change c < H.lo (H.starts f)+10*a.length at stop
  unfold Grid.hi at full
  omega

theorem Margin.tally (h : Margin mark F X U D Z l r s c π)
    (pre : U <+: X) (src : U <+: D) (eq : Z = F++ten W++G)
    (hw : Primitive W) (st : Stream12 T one W) (stream : Stream32 T one W)
    (sl : GridSlice D Z c π L)
    (hi : L ≤ F.length+10*W.length)
    (far : L=F.length+10*W.length ∨ Far T one D (π+(L-c))) :
    ∃ d b, Tally mark F X U D Z c π L d b := by
  let d := min L (c+(U.length-π))
  have dc : d ≤ c+(U.length-π) := min_le_right .. 
  have dl : d ≤ L := min_le_left ..
  have cl := sl.order
  have low : c ≤ d := le_min cl (Nat.le_add_right ..)
  let H := mark.sheet F.length
  rcases h.kind with ⟨f,loF,hiF,reg,terminal,side,cap,reader,give⟩|⟨rfl,reg,clip⟩
  · have base := soft_base mark eq side (cl.trans hi)
    change H.starts c ≤ H.ends f+2 at base
    have hard : H.ends d ≤ H.starts c+2 := by
      by_contra! bad
      have p := (H.ends_spec.mp (show H.starts c+2 < H.ends d by omega)).2
      change U.length < π+(H.hi (H.starts c+2)-c) at cap
      have cp := (H.contains_iff (a:=c) (b:=d) (i:=H.starts c+2)).mpr
        ⟨by omega,by omega⟩
      have := cp.2.1
      have := H.pos
      unfold Grid.hi at cap p
      omega
    have silent (no : ¬ArmReader T one X U) : H.ends d ≤ H.starts c := by
      by_contra! bad
      have hit := (H.contains_iff (a:=c) (b:=d) (i:=H.starts c)).mpr ⟨le_rfl,by omega⟩
      apply no
      apply reader
      change π+(H.lo (H.starts c)-c)+10*a.length ≤ U.length
      have start := hit.2.1
      have last := hit.2.2
      have small : 10*a.length ≤ H.width := mark.start
      have := H.pos
      unfold Grid.hi at last
      omega
    refine ⟨d,f,rfl,terminal,?_,fun _ => reg,.inl ⟨loF,hiF,side,hard,silent⟩,base,?_,?_⟩
    · intro edge sum
      have : d = c+(U.length-π) := by unfold d at *;omega
      change H.ends d = H.ends f+4 at sum
      have := H.ends_le_starts c
      have pos : c < d := lt_of_not_ge (fun bad => by have := H.ends_mono bad;omega)
      exact give _ (by omega) sum
    · change H.ends d ≤ H.ends f+4
      omega
    rintro ⟨_,no⟩
    change H.ends d ≤ H.ends f+2
    have := silent no
    omega
  have zero : H.starts F.length = 0 := sheet_zero mark _
  by_cases no : U.length ≤ π
  · have same : d = F.length := by omega
    have limit : H.ends d = 0 := by rw [same];have := H.ends_le_starts F.length;omega
    refine ⟨d,F.length,rfl,?_,?_,fun h => reg h _,.inr ⟨rfl,?_⟩,?_,?_,?_⟩
    · intro bad;have := mark.mark_pos;omega
    · intro _ bad;rw [same] at bad;omega
    · intro _ _ bad;rw [same] at bad;omega
    · change H.starts F.length ≤ _;omega
    · change H.ends d ≤ _;omega
    intro;change H.ends d ≤ _;omega
  have pair := clip.resolve_left no
  have fit : π+(d-F.length) ≤ U.length := by omega
  have part := sl.reduce_end low dl
  obtain ⟨b,e,clips,count⟩ := GridSlice.clipped (O:=plain D) (Y:=plain Z) part
    pre src fit stream eq le_rfl (dl.trans hi) mark hw
    (fun y z a b cy cz h₁ h₂ h₃ => pair y z a b cy cz h₁ h₂ (h₃.trans fit))
  have terminal := clips.terminal (Y:=plain Z) part pre src fit mark hw eq (dl.trans hi)
  refine ⟨d,b,rfl,terminal,?_,fun h => reg h _,.inr ⟨rfl,?_⟩,?_,?_,?_⟩
  · intro endp sum
    have full : U.length = π+(d-F.length) := by unfold d at *;omega
    have raw := count.raw (Y:=plain Z) clips sl pre src full dl st eq hw hi far
    exact raw.donor (Y:=plain Z) sl pre src full dl st eq hw hi (by simpa only [sheet_whole] using sum)
  · intro endp quiet sum
    have full : U.length = π+(d-F.length) := by unfold d at *;omega
    have raw := count.raw (Y:=plain Z) clips sl pre src full dl st eq hw hi far
    exact raw.tightTwo quiet (by simpa only [sheet_whole] using sum)
  · change H.starts F.length ≤ _;omega
  · simpa only [sheet_whole] using count.four
  rintro ⟨endp,quiet⟩
  have full : U.length = π+(d-F.length) := by unfold d at *;omega
  have raw := count.raw (Y:=plain Z) clips sl pre src full dl st eq hw hi far
  simpa only [sheet_whole] using raw.two quiet

end Burnside253.Paths.Track
end

-- Burnside253/SoftPair
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Glue the two copies at an exposed interval, retaining the actual
endpoints of the old word as well as both possible donors. -/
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

theorem stream12_back (st : Stream12 T one W) : Stream12 T one (invRev W) := by
  intro b root P pw pa
  have sel : Selection.Root T k b := root
  have rev := fracPower_invRev pw
  rw [FreeGroup.invRev_invRev] at rev
  have short := st (sel.inverse le_rfl) rev (fracPower_invRev pa)
  simpa only [FreeGroup.invRev_length] using short

structure Spread (mark : CyclicMark T one W a P Q i)
    (X Z U M V D R F G : Wd m) (c π c' π' d e b b' : ℕ) : Prop where
  word : D = U++M++V
  eq : R = F++ten W++G
  hw : Primitive W
  st : Stream12 T one W
  stream : Stream32 T one W
  low : F.length ≤ c
  high : G.length ≤ c'
  order : c+c' ≤ R.length
  west : π+(R.length-c'-c) = D.length-π'
  east : π'+(R.length-c-c') = D.length-π
  slice : GridSlice D R c π (R.length-c')
  reverse : GridSlice (invRev D) (invRev R) c' π' (R.length-c)
  wallL : c=F.length ∨ Far T one (invRev D) (D.length-π)
  wallR : c'=G.length ∨ Far T one D (D.length-π')
  left : Tally mark F X U D R c π (R.length-c') d b
  right : Tally mark.rev (invRev G) (invRev Z) (invRev V) (invRev D) (invRev R) c' π' (R.length-c) e b'

theorem Margin.join (h : Margin mark F X U D R l r s c π)
    (j : Margin mark.rev (invRev G) (invRev Z) (invRev V) (invRev D) (invRev R)
      (R.length-r) (R.length-l) (D.length-(s+(r-l))) c' π')
    (lr : l ≤ r) (word : D = U++M++V) (eq : R = F++ten W++G)
    (hw : Primitive W) (st : Stream12 T one W) (stream : Stream32 T one W)
    (pre : U <+: X) (suf : V <:+ Z) :
    ∃ d e b b', Spread mark X Z U M V D R F G c π c' π' d e b b' := by
  have old := h.slice.oldBound
  have cap := h.slice.bound
  have fromR := j.slice.oldBound
  rw [FreeGroup.invRev_length] at fromR
  have a₁ := h.edge
  have a₂ := j.edge
  have bl := h.shift
  have br := j.shift
  have lo := h.low
  have hi := j.low
  rw [FreeGroup.invRev_length] at hi
  have len : R.length = F.length+10*W.length+G.length := by
    rw [eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  have order : c+c' ≤ R.length := by omega
  have align : π+(R.length-c')=D.length-π'+c := by omega
  have west : π+(R.length-c'-c) = D.length-π' := by omega
  have east : π'+(R.length-c-c') = D.length-π := by omega
  have sl := h.slice.sew j.slice a₁ lr align (by omega)
  have rs := sl.reflect
  rw [show R.length-(R.length-c')=c' by omega,
    show D.length-(π+(R.length-c'-c))=π' by omega] at rs
  have wall := j.wall
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length,FreeGroup.invRev_length] at wall
  have src : U <+: D := ⟨M++V,by rw [word,List.append_assoc]⟩
  have src' : V <:+ D := ⟨U++M,word.symm⟩
  have eq' : invRev R = invRev G++ten (invRev W)++invRev F := by
    simp only [eq,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  obtain ⟨d,b,m₁⟩ := h.tally pre src eq hw st stream sl (by omega)
    (by rw [west];exact wall.imp_left (by intro;omega))
  obtain ⟨e,b',m₂⟩ := j.tally (prefix_invRev_of_suffix suf) (prefix_invRev_of_suffix src')
    eq' (S41.primitive_invRev hw) (stream12_back st) (reverse_stream stream) rs
    (by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega)
    (by rw [east,FreeGroup.invRev_length,FreeGroup.invRev_length];exact h.wall.imp_left (by intro;omega))
  exact ⟨d,e,b,b',word,eq,hw,st,stream,lo,hi,order,west,east,sl,rs,h.wall,wall,m₁,m₂⟩

end Burnside253.Paths.Track
end

-- Burnside253/SoftNumbers
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Joint bound on the ends. Neither cut can absorb the entire copy. -/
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

variable {A₁ A₂ : Prop}

structure Room (H J : Grid) (L c c' d e b b' : ℕ) (A₁ A₂ : Prop) : Prop where
  mirror : Opposed H J L
  total : H.ends b + J.ends b' + 8 ≤ H.size
  first : Estimate H c d b (d < L-c' ∧ ¬ A₁)
  last : Estimate J c' e b' (e < L-c ∧ ¬ A₂)
  order : c+c' ≤ L

namespace Room
variable (a₁ : Room H H' L c c' d e b b' A₁ A₂)
include a₁

theorem reverse : Room H' H L c' c e d b' b A₂ A₁ := by
  have tot := a₁.total
  have eq := a₁.mirror.size
  have ord := a₁.order
  exact ⟨a₁.mirror.symm,by omega,a₁.last,a₁.first,by omega⟩

theorem space : d < L-c' := by
  have ord := a₁.order
  have co := a₁.mirror.complement (show c' ≤ L by omega)
  have tot := a₁.total
  have rhs := a₁.last.base
  have lhs := a₁.first.cap
  by_contra! bad
  have := H.ends_mono bad
  omega

theorem cap : H.starts d ≤ H.ends b + 5 := by
  have := a₁.first.cap
  have := H.starts_le_ends_add_one d
  omega

theorem quiet (no : ¬ A₁) : H.starts d ≤ H.ends b + 3 := by
  have := a₁.first.small ⟨a₁.space,no⟩
  have := H.starts_le_ends_add_one d
  omega

theorem gone (cut : c=d) :
    1 ≤ H.whole d (L-e) ∧ (H.starts c=0 → 3 ≤ H.whole d (L-e)) := by
  have tot := a₁.total
  have rhs := a₁.reverse.cap
  have lhs := a₁.first.base
  have es := a₁.reverse.space
  rw [a₁.mirror.middle (by omega),←cut]
  omega

theorem same : H.whole d (L-e) = H'.whole e (L-d) := by
  have ds := a₁.space
  have es := a₁.reverse.space
  rw [a₁.mirror.middle (by omega),a₁.mirror.symm.middle (by omega),a₁.mirror.size,Nat.add_comm]

theorem two (no : ¬A₁ ∧ ¬A₂) : 2 ≤ H.whole d (L-e) ∧
    (c=d → 3 ≤ H.whole d (L-e)) ∧ (c'=e → 3 ≤ H.whole d (L-e)) := by
  have tot := a₁.total
  have rhs := a₁.reverse.quiet no.2
  have lhs := a₁.quiet no.1
  have es := a₁.reverse.space
  have base := a₁.first.base
  have alt := a₁.last.base
  rw [a₁.mirror.middle (by omega)]
  constructor
  · omega
  constructor
  · intro eq;rw [←eq];omega
  · intro eq;rw [←eq];omega

theorem tight (no : ¬A₂) (nil : H.whole d (L-e) = 0) :
    H.ends d = H.ends b+4 ∧ H'.ends e = H'.ends b'+2 ∧
    H.starts d=H.ends d+1 ∧ H'.starts e=H'.ends e+1 ∧
    H.starts d + H'.starts e = H.size ∧ H.ends b + H'.ends b' + 8 = H.size := by
  have tot := a₁.total
  have rhs := a₁.last.small ⟨a₁.reverse.space,no⟩
  have lhs := a₁.first.cap
  have es := a₁.reverse.space
  have := H.starts_le_ends_add_one d
  have := H'.starts_le_ends_add_one e
  rw [a₁.mirror.middle (by omega)] at nil
  omega
end Room

namespace Spread
variable (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
include h
local notation "H₁" => mark.sheet F.length
local notation "H₂" => mark.rev.sheet (List.length (invRev G))

theorem room : Room H₁ H₂ R.length c c' d e b b'
    (ArmReader T one X U) (ArmReader T one (invRev Z) (invRev V)) := by
  refine ⟨opposed_sheet mark h.eq,?_,h.left.result,h.right.result,h.order⟩
  have tot := mark.end_sum h.left.terminal h.right.terminal
  rw [sheet_whole,sheet_whole] at tot
  change (H₁).ends b + (H₂).ends b' + 8 ≤ 9+delta i W.length P.length
  omega

theorem cuts : d = c+(U.length-π) ∧ e = c'+(V.length-π') := by
  have ll := h.room.space
  have rr := h.room.reverse.space
  have lcut := h.left.edge
  have rcut := h.right.edge
  rw [FreeGroup.invRev_length] at rcut
  omega

theorem endp : R.length-c' ≤ F.length+10*W.length := by
  have len : R.length=F.length+10*W.length+G.length := by
    rw [h.eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  have := h.high
  omega

theorem len : D.length = U.length+M.length+V.length := by
  rw [h.word,List.length_append,List.length_append]

theorem zone : c ≤ d ∧ c' ≤ e ∧ d+e ≤ R.length ∧ U.length ≤ π+(d-c) ∧
    π+(R.length-e-c) ≤ U.length+M.length := by
  obtain ⟨lcut,rcut⟩ := h.cuts
  have w := h.west
  have o := h.order
  have x := h.len
  have sl := h.room.space
  have sr := h.room.reverse.space
  omega
end Spread
end Burnside253.Paths.Track
end

-- Burnside253/SoftZone
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! Classify the middle by whole marks. A missing arm gives an
actual one-sided window in the other orientation. -/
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

def OneSafe (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (X Z U M V : Wd m) : Prop :=
  (OneWindow T one U M V ∨ OneWindow T one (invRev V) (invRev M) (invRev U)) →
    ¬ArmReader T one X U ∧ ¬ArmReader T one (invRev Z) (invRev V)

namespace Spread
variable (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
include h
local notation "H₁" => mark.sheet F.length
local notation "H₂" => mark.rev.sheet (List.length (invRev G))


theorem upper (shape : SoftShape T one X Z U M V) :
    (H₁).whole d (R.length-e) ≤ 3 := by
  obtain ⟨lo,hi,ord,early,late⟩ := h.zone
  by_contra! bad
  unfold Grid.whole at bad
  obtain ⟨idx,l,r⟩ := ((H₁).contains_iff (a:=d) (b:=R.length-e)
    (i:=(H₁).starts d+3)).mpr ⟨by omega,by omega⟩
  have l₀ := (((H₁).contains_iff (a:=d) (b:=R.length-e)
    (i:=(H₁).starts d)).mpr ⟨le_rfl,by omega⟩).2.1
  have out := shape.layout.arm (O:=plain D) (Y:=plain R) h.slice mark h.eq h.word
    h.hw h.endp idx (lo.trans l₀) (r.trans (Nat.sub_le_sub_left hi _))
  omega

theorem empty (free : Sec72.Free (nextRoots T one).set 10 M) :
    (H₁).whole d (R.length-e) = 0 := by
  obtain ⟨lo,hi,ord,early,late⟩ := h.zone
  by_contra! bad
  unfold Grid.whole at bad
  obtain ⟨idx,l,r⟩ := ((H₁).contains_iff (a:=d) (b:=R.length-e)
    (i:=(H₁).starts d)).mpr ⟨le_rfl,by omega⟩
  have out := GridSlice.free_piece (O:=plain D) (Y:=plain R) h.slice mark h.eq h.word
    free idx (lo.trans l) (r.trans (Nat.sub_le_sub_left hi _)) (by omega)
  omega

theorem singleR (gone : V.length ≤ π') (arm : π ≤ U.length) :
    OneWindow T one U M V := by
  have ec : c' = e := by have := h.cuts.2;omega
  obtain ⟨min₁,min₃⟩ := h.room.reverse.gone ec
  rw [←h.room.same,←ec,h.cuts.1] at min₁ min₃
  refine ⟨plain D,plain R,c,π,R.length-c',F,W,G,a,P,Q,i,mark,h.slice,h.word,h.eq,
    h.hw,h.st,h.low,h.endp,arm,?_,min₁,?_⟩
  · have := h.len
    rw [h.west];omega
  rw [h.west]
  rcases h.wallR with edge|far
  · right
    apply min₃
    rw [edge,←(show (invRev G).length=G.length from FreeGroup.invRev_length),sheet_zero]
  exact .inl far

theorem singleL (gone : U.length ≤ π) (arm : π' ≤ V.length) :
    OneWindow T one (invRev V) (invRev M) (invRev U) := by
  have dc : c = d := by have := h.cuts.1;omega
  obtain ⟨min₁,min₃⟩ := h.room.gone dc
  rw [h.room.same,←dc,h.cuts.2] at min₁ min₃
  have high : R.length-c ≤ G.length+10*W.length := by
    have len : R.length=F.length+10*W.length+G.length := by
      rw [h.eq,List.length_append,List.length_append,ten,length_flatten_replicate]
    have := h.low
    omega
  refine ⟨plain (invRev D),plain (invRev R),c',π',R.length-c,invRev G,invRev W,invRev F,
    invRev a,invRev P,invRev Q,_,mark.rev,h.reverse,?_,?_,S41.primitive_invRev h.hw,
    stream12_back h.st,?_,?_,?_,?_,?_,?_⟩
  · change invRev D = _
    simp only [h.word,FreeGroup.invRev_append,List.append_assoc]
  · change invRev R = _
    simp only [h.eq,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  · rw [FreeGroup.invRev_length];exact h.high
  · rwa [FreeGroup.invRev_length,FreeGroup.invRev_length]
  · rwa [FreeGroup.invRev_length]
  · have := h.len
    rw [h.east,FreeGroup.invRev_length,FreeGroup.invRev_length];omega
  · rw [(show (invRev V).length=V.length from FreeGroup.invRev_length)];exact min₁
  rw [h.east,(show (invRev V).length=V.length from FreeGroup.invRev_length)]
  rcases h.wallL with edge|far
  · right
    apply min₃
    rw [edge,sheet_zero]
  exact .inl far

theorem at_least_one (shape : SoftShape T one X Z U M V) :
    π < U.length ∨ π' < V.length := by
  by_contra! none
  have cd : c=d := by have := h.cuts.1; omega
  have ce : c'=e := by have := h.cuts.2; omega
  have a₁ := h.room.first.base
  have a₂ := h.room.last.base
  have tot := h.room.total
  have top := h.upper shape
  have sp := h.room.reverse.space
  rw [h.room.mirror.middle (by omega),←cd,←ce] at top
  omega

end Spread
end Burnside253.Paths.Track
end

-- Burnside253/SoftReceive
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Equality at a receiving end yields two actual distinct splits
or a last mark untouched in both source and operand. -/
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

def BothSplits (H : Grid) (q b c : ℕ) : Prop :=
  q < b ∧ b < c ∧ H.starts b = H.ends b+1 ∧ H.starts c = H.ends c+1 ∧
    H.ends c = H.starts b

def Receiving (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X D : Wd m) (H : Grid) (q c π d b : ℕ) : Prop :=
  (BothSplits H q b c ∧ H.whole c d = 0) ∨
  (c=q ∧ 2 ≤ H.whole c d ∧
    ∀ l r, eitherMark (nextRoots T one) D X l r →
      r ≤ π+(H.lo (H.ends d-1)-c) ∨ π+(H.hi (H.ends d-1)-c) ≤ l)

theorem side_splits (mark : CyclicMark T one W a P Q i) (eq : Z=F++ten W++G)
    (side : Geometry.Side (nextRoots T one).family Z b c)
    (bound : c ≤ F.length+10*W.length) (first : F.length ≤ b) (last : b ≤ c)
    (full : (mark.sheet F.length).starts c = (mark.sheet F.length).ends b+2) :
    BothSplits (mark.sheet F.length) F.length b c := by
  let H := mark.sheet F.length
  have empty : H.ends c ≤ H.starts b := by
    by_contra! bad
    have hit := (H.contains_iff (a:=b) (b:=c) (i:=H.starts b)).mpr ⟨le_rfl,bad⟩
    have gate := mark.mark_gate (r:=H.starts b) eq (hit.2.2.trans bound)
    have stop := face_before side gate hit.2.1
    have width : 10*a.length ≤ H.width := mark.start
    have endp := hit.2.2
    change c < H.lo (H.starts b)+10*a.length at stop
    unfold Grid.hi at endp
    omega
  change H.starts c = H.ends b+2 at full
  have := H.starts_le_ends_add_one b
  have := H.starts_le_ends_add_one c
  have zero : H.starts F.length = 0 := sheet_zero mark _
  change BothSplits H F.length b c
  unfold BothSplits
  have pos : F.length < b := lt_of_le_of_ne first (by intro h;rw [h] at zero;omega)
  have lt : b < c := lt_of_le_of_ne last (by intro h;rw [←h] at full;omega)
  omega

namespace Tally
variable (h : Tally mark F X U D Z c π L d b)
include h

theorem receive (eq : Z=F++ten W++G) (bound : c ≤ F.length+10*W.length)
    (edge : d < L) (no : ¬ArmReader T one X U)
    (full : (mark.sheet F.length).ends d = (mark.sheet F.length).ends b + 2) :
    Receiving T one X D (mark.sheet F.length) F.length c π d b := by
  rcases h.account with ⟨lo,hi,side,_,quiet⟩|⟨cut,give⟩
  · have := quiet no
    have := h.result.base
    exact .inl ⟨side_splits mark eq side bound lo hi (by omega),by unfold Grid.whole;omega⟩
  refine .inr ⟨cut,?_,give edge no full⟩
  rw [Grid.whole,cut,sheet_zero];omega

theorem source (eq : Z=F++ten W++G) (bound : c ≤ F.length+10*W.length)
    (edge : d < L)
    (full : (mark.sheet F.length).ends d = (mark.sheet F.length).ends b + 4) :
    Donor T one X U c π d (mark.sheet F.length) ∧
      ((BothSplits (mark.sheet F.length) F.length b c ∧ (mark.sheet F.length).whole c d=2) ∨
      (c=F.length ∧ 4 ≤ (mark.sheet F.length).whole c d)) := by
  refine ⟨h.donate edge full,?_⟩
  rcases h.account with ⟨lo,hi,side,cap,_⟩|⟨cut,_⟩
  · have := h.result.base
    exact .inl ⟨side_splits mark eq side bound lo hi (by omega),by unfold Grid.whole;omega⟩
  refine .inr ⟨cut,?_⟩
  rw [Grid.whole,cut,sheet_zero];omega
end Tally
end Burnside253.Paths.Track
end

-- Burnside253/SoftInside
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! If the middle is free, the two cuts strictly split adjacent marks,
both inside the common copy. If there is no reader, equality at two
marks forces the two cuts and both receiving ends. -/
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

variable {A₁ A₂ : Prop}

structure CutsInside (H : Grid) (c d r z w : ℕ) : Prop where
  first : H.lo (H.ends d) < d ∧ d < H.hi (H.ends d)
  last : H.lo (H.ends d+w) < r ∧ r < H.hi (H.ends d+w)
  index : H.ends d+w < H.size
  low : c ≤ H.lo (H.ends d)
  high : H.hi (H.ends d+w) ≤ z

namespace Room
variable (h : Room H H' L c c' d e b b' A₁ A₂)
include h

theorem inside (reach : H.ends b+2 ≤ H.ends d) (reach' : H'.ends b'+2 ≤ H'.ends e)
    (cut : H.starts d=H.ends d+1) (cut' : H'.starts e=H'.ends e+1)
    (sum : H.starts d + H'.starts e + t = H.size) :
    CutsInside H c d (L-e) (L-c') (t+1) := by
  have base := h.first.base
  have other := h.last.base
  have ord := h.order
  have size := h.mirror.size
  have cap := h.mirror.complement (show c' ≤ L by omega)
  obtain ⟨idx1,lo1,r1⟩ := (H.contains_iff (a:=c) (b:=L-c') (i:=H.ends d)).mpr ⟨by omega,by omega⟩
  obtain ⟨idx2,lo2,r2⟩ := (H.contains_iff (a:=c) (b:=L-c') (i:=H.ends d+(t+1))).mpr
    ⟨by omega,by omega⟩
  have strict : d < H.hi (H.ends d) :=
    lt_of_not_ge (fun ge => (Nat.lt_irrefl _ (H.ends_spec.mpr ⟨idx1,ge⟩)))
  have start := (H.starts_spec.mp (show H.ends d < H.starts d by omega)).2
  obtain ⟨idx',start'⟩ := H'.starts_spec.mp (show H'.ends e < H'.starts e by omega)
  have strict' : e < H'.hi (H'.ends e) :=
    lt_of_not_ge (fun ge => (Nat.lt_irrefl _ (H'.ends_spec.mpr ⟨idx',ge⟩)))
  obtain ⟨a₁,a₂⟩ := h.mirror.at_pair (H.ends d+(t+1)) (H'.ends e) (by omega)
  exact ⟨⟨start,strict⟩,⟨by omega,by omega⟩,idx2,lo1,r2⟩

theorem balanced (no : ¬A₁ ∧ ¬A₂) (eq : H.whole d (L-e) = 2) :
    H.ends d = H.ends b+2 ∧ H'.ends e = H'.ends b'+2 ∧
    H.starts d=H.ends d+1 ∧ H'.starts e=H'.ends e+1 ∧
    H.starts d + H'.starts e + 2 = H.size ∧ H.ends b+H'.ends b'+8 = H.size := by
  have tot := h.total
  have rhs := h.last.small ⟨h.reverse.space,no.2⟩
  have lhs := h.first.small ⟨h.space,no.1⟩
  have es := h.reverse.space
  have := H.starts_le_ends_add_one d
  have := H'.starts_le_ends_add_one e
  rw [h.mirror.middle (by omega)] at eq
  omega

theorem absent (no : ¬ A₂) (miss : c=d) (cap : H.whole d (L-e) ≤ 3) :
    H.starts c = H.ends b+2 ∧ H'.ends e = H'.ends b'+2 ∧
    H'.starts e = H'.ends e+1 ∧ H.ends b+H'.ends b'+8 = H.size ∧
      H.whole d (L-e) = 3 := by
  have tot := h.total
  have rhs := h.last.small ⟨h.reverse.space,no⟩
  have lhs := h.first.base
  have es := h.reverse.space
  have := H'.starts_le_ends_add_one e
  rw [h.mirror.middle (by omega),←miss] at cap ⊢
  omega
end Room
end Burnside253.Paths.Track
end

-- Burnside253/CapAccess
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

variable {N t : ℕ} {O : Config m} {v : ℕ → ℕ}

theorem cap_slide
    (word : D=P++(List.replicate 111 a).flatten++Q) :
    LetterBlock D D P.length (P.length+a.length) (111*a.length-a.length) :=
  Index.block_shift (O:=⟨D,fun _ => ⟨0,0⟩⟩) word (by decide)

theorem cap_access
    (ix : Index (nextRoots T hn) N v O)
    (word : O.w=P++(List.replicate 111 a).flatten++Q)
    (maximal : HeavyCap T hn O.w P.length a.length q)
    (rich45 : Square.Rich (nextRoots T hn) O.w q I)
    (short : I.width < a.length+q)
    (l : P.length+3*a.length ≤ I.start)
    (u : I.start+7*a.length ≤ P.length+111*a.length) :
    ∃ t, On N t ∧ I = O.s t ∧ q = v t := by
  let L := I.start-3*a.length
  have wide := rich45.width
  have hl : P.length ≤ L := by unfold L;omega
  have hr : L+10*a.length ≤ P.length+111*a.length := by unfold L;omega
  have here : Orbit.inner L a.length I := by
    unfold Orbit.inner Span.stop L;omega
  have best := Orbit.top rich45 here (fun d J rj jt => maximal _ _ rj
      (hl.trans_lt jt.1) (jt.2.trans_le hr))
  let prev : Span := ⟨I.start-a.length,I.width⟩
  let next : Span := ⟨I.start+a.length,I.width⟩
  have low : Square.Rich (nextRoots T hn) O.w q prev :=
    (cap_slide word).symm.rich45 rich45 (by omega) (by unfold Span.stop;omega) (by simp only [prev];omega) rfl
  have high : Square.Rich (nextRoots T hn) O.w q next :=
    (cap_slide word).rich45 rich45 (by omega) (by unfold Span.stop;omega) (by simp only [next];omega) rfl
  obtain ⟨t,on,e,s⟩ := ix.essential rich45 (best.core rich45 here
    ⟨⟨_,_,low,by simp only [prev,L];omega,by simp only [prev];omega⟩,
      ⟨_,_,high,by simp only [next];omega,by simp only [next,Span.stop,L];omega⟩⟩)
  exact ⟨_,on,e.symm,s.symm⟩

#print axioms cap_access
end Burnside253.Paths.WindowTurn
end

-- Burnside253/CapAlign
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

theorem slide_cap_before (word : D=P++(List.replicate 111 a).flatten++Q)
    (late : P.length+90*a.length ≤ F.length)
    (rich45 : Square.Rich (nextRoots T hn) D q I) (short : I.width < a.length+q)
    (l : P.length < I.start) (h : I.stop < P.length+111*a.length) :
    ∃ J, Square.Rich (nextRoots T hn) D q J ∧ J.width < a.length+q ∧
      P.length < J.start ∧ J.start+21*q ≤ F.length := by
  suffices aux : ∀ d : ℕ, I.start ≤ d →
      ∃ J, Square.Rich (nextRoots T hn) D q J ∧ J.width < a.length+q ∧
        P.length < J.start ∧ J.start+21*q ≤ F.length by exact aux _ le_rfl
  intro d sz
  induction d generalizing I with
  | zero => omega
  | succ d ih =>
    have wide := rich45.width
    by_cases yes : I.start+21*q ≤ F.length
    · exact ⟨I,rich45,short,l,yes⟩
    let J : Span := ⟨I.start-a.length,I.width⟩
    have hit : Square.Rich (nextRoots T hn) D q J :=
      (cap_slide word).symm.rich45 rich45 (by omega) (by omega) (by simp only [J];omega) rfl
    exact ih hit short (by simp only [J];omega)
      (by unfold Span.stop at h; simp only [Span.stop,J];omega) (by simp only [J];omega)

theorem align_cap (word : D=P++(List.replicate 111 a).flatten++Q)
    (late : P.length+90*a.length ≤ F.length) (early : F.length ≤ P.length+94*a.length)
    (rich45 : Square.Rich (nextRoots T hn) D q I) (short : I.width < a.length+q)
    (l : P.length < I.start) (h : I.stop < P.length+111*a.length) :
    ∃ J, Square.Rich (nextRoots T hn) D q J ∧ J.width < a.length+q ∧
      P.length+3*a.length ≤ J.start ∧ J.start+21*q ≤ F.length ∧
      F.length+21*q ≤ J.stop+a.length := by
  obtain ⟨Z,rZ,sh,b,u⟩ := slide_cap_before word late rich45 short l h
  suffices aux : ∀ (d : ℕ) (B : Span), Square.Rich (nextRoots T hn) D q B →
      B.width < a.length+q → P.length < B.start → B.start+21*q ≤ F.length → F.length-B.start ≤ d →
      ∃ J, Square.Rich (nextRoots T hn) D q J ∧ J.width < a.length+q ∧
        P.length+3*a.length ≤ J.start ∧ J.start+21*q ≤ F.length ∧
        F.length+21*q ≤ J.stop+a.length by exact aux _ Z rZ sh b u le_rfl
  intro d
  induction d with
  | zero =>
    intro B rb _ _ x y
    have := (LetterBlock.bar rb).pos
    omega
  | succ d ih =>
    intro B rb small low under sz
    have wide := rb.width
    by_cases yes : F.length+21*q ≤ B.stop+a.length
    · exact ⟨B,rb,small,by unfold Span.stop at yes;omega,under,yes⟩
    let J : Span := ⟨B.start+a.length,B.width⟩
    have hit : Square.Rich (nextRoots T hn) D q J :=
      (cap_slide word).rich45 rb low (by unfold Span.stop;omega) (by simp only [J];omega) rfl
    unfold Span.stop at yes
    exact ih J hit small (by simp only [J];omega) (by simp only [J];omega) (by simp only [J];omega)
#print axioms align_cap
end Burnside253.Paths.WindowTurn
end

-- Burnside253/CapSites
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

variable {N t : ℕ} {O : Config m} {v : ℕ → ℕ}
    {ix : Index (nextRoots T hn) N v O}

theorem cap_locations
    (ix : Index (nextRoots T hn) N v O) (ord : Ordered (nextRoots T hn) N v O)
    (word : O.w=P++(List.replicate 111 a).flatten++Q)
    (first : On N t) (span : I=O.s t) (per : q=v t)
    (wide : 45*q ≤ I.width) (maximal : HeavyCap T hn O.w P.length a.length q)
    (cover : a.length ≤ I.width+1) (short : I.width < a.length+q)
    (l : P.length+3*a.length ≤ I.start) (u : I.start ≤ P.length+94*a.length)
    (d : ℕ) (hd : d ≤ 9) :
    On N (t+d) ∧ (O.s (t+d)).start = I.start+d*a.length ∧
      (O.s (t+d)).width = I.width ∧ v (t+d) = q := by
  induction d with
  | zero =>
    simp only [Nat.add_zero,Nat.zero_mul]
    rw [span]
    exact ⟨first,rfl,rfl,per.symm⟩
  | succ d ih =>
    obtain ⟨on,start,width,pd⟩ := ih (by omega)
    have extent := Nat.mul_le_mul_right a.length (show d≤8 by omega)
    obtain ⟨J,b,s,w⟩ := (ord.bar _ on).next_power word (by omega)
      (by unfold Span.stop;omega)
    have old := ix.rich45 on
    rw [pd] at old
    have rj : Square.Rich (nextRoots T hn) O.w q J :=
      (cap_slide word).rich45 old (by omega) (by unfold Span.stop;omega) (by omega) w.symm
    obtain ⟨e,he,eq,ep⟩ := cap_access ix word maximal rj (by omega) (by omega) (by omega)
    rw [eq] at s w
    have lt : t+d < e := by
      rcases lt_trichotomy (t+d) e with lt|same|gt
      · exact lt
      · rw [same] at s;omega
      have := ord.lt _ _ he on gt;omega
    have next : e=t+d+1 := by
      by_contra! diff
      have gap := ix.gap31 on (show On N (t+d+1) from ⟨by omega,by have := he.2;omega⟩) he
        (by omega) (by omega)
      have pos := (ord.bar _ (show On N (t+d+1) from ⟨by omega,by have := he.2;omega⟩)).pos
      unfold Span.stop at gap;omega
    rw [Nat.succ_mul,← Nat.add_assoc t d 1,←next]
    exact ⟨he,by omega,by omega,by omega⟩
#print axioms cap_locations
end Burnside253.Paths.WindowTurn
end

-- Burnside253/CapRange
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

variable {N t : ℕ} {O : Config m} {v : ℕ → ℕ}
    {ix : Index (nextRoots T hn) N v O}

set_option maxHeartbeats 800000 in
theorem cap_range
    (ix : Index (nextRoots T hn) N v O) (ord : Ordered (nextRoots T hn) N v O)
    (word : O.w=P++(List.replicate 111 a).flatten++Q)
    (rich45 : Square.Rich (nextRoots T hn) O.w q I)
    (maximal : HeavyCap T hn O.w P.length a.length q)
    (cover : a.length ≤ I.width+1) (short : I.width < a.length+q)
    (l : P.length+3*a.length ≤ I.start) (under : I.start + 21*q ≤ F.length)
    (above : F.length + 21*q ≤ I.stop+a.length)
    (early : F.length ≤ P.length+94*a.length)
    (room : I.start+21*q+8*a.length+G.length ≤ O.w.length) :
    ∃ t, LongShift O v N P.length a.length t (t+9) 1 ∧
      F.length + 21*v (t+1) ≤ (O.s (t+1)).stop ∧
      (O.s (t+8)).start+21*v (t+8)+G.length ≤ O.w.length := by
  have wide := rich45.width
  obtain ⟨t,first,eq,p⟩ := cap_access ix word maximal rich45 short l (by omega)
  have data := cap_locations ix ord word first eq p wide maximal cover short l (by omega)
  have inside (j : ℕ) (hj : t ≤ j ∧ j ≤ t+9) : InsideLong O N P.length a.length j := by
    obtain ⟨on,s,w,_⟩ := data (j-t) (by omega)
    rw [Nat.add_sub_of_le hj.1] at on s w
    have := Nat.mul_le_mul_right a.length (show j-t≤9 by omega)
    exact ⟨on,by omega,by unfold Span.stop;omega⟩
  refine ⟨t,⟨inside _ (by omega),inside _ (by omega),inside,by omega,?_⟩,?_,?_⟩
  · intro j lo hi
    obtain ⟨_,s,w,p⟩ := data (j-t) (by omega)
    obtain ⟨_,s',w',p'⟩ := data (j-t+1) (by omega)
    rw [Nat.add_sub_of_le lo] at s w p
    rw [← Nat.add_assoc,Nat.add_sub_of_le lo,Nat.succ_mul] at s'
    rw [← Nat.add_assoc,Nat.add_sub_of_le lo] at w' p'
    exact ⟨by omega,by omega,by omega⟩
  · obtain ⟨_,s,w,p⟩ := data 1 (by omega)
    rw [Nat.one_mul] at s
    unfold Span.stop at above ⊢
    omega
  obtain ⟨_,s,w,p⟩ := data 8 (by omega)
  omega
#print axioms cap_range
end Burnside253.Paths.WindowTurn
end

-- Burnside253/CapThrow
section
-- SPDX-License-Identifier: GPL-3.0-only




namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W P Q : Wd m}

set_option maxHeartbeats 1600000 in
theorem Prepared.reject_long_cap [Burnside253.Paths.Hub.Stable T] (mix : Mix T ∨ 211 ≤ n)
    {D : Wd m} {I : Square.Span} {q : ℕ}
    (prep : Prepared T one L E R U M V D)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft D L F) (mr : ¬ ReachesRight D R G)
    (room : I.start+21*q+8*W.length+G.length ≤ D.length)
    (eq : D = P++(List.replicate 111 W).flatten++Q)
    (structured : SplitCenter (nextRoots T one) M)
    (rich45 : Square.Rich (nextRoots T one) D q I)
    (maximal : HeavyCap T one D P.length W.length q)
    (cover : W.length ≤ I.width+1) (short : I.width < W.length+q)
    (start : P.length+3*W.length ≤ I.start)
    (under : I.start+21*q ≤ F.length)
    (above : F.length+21*q ≤ I.stop+W.length)
    (early : F.length ≤ P.length+94*W.length) : False := by
  have fl := (show Computed T D D from prep.fixed).input (by omega)
  obtain ⟨K,v,Y,ey,valid,il,core⟩ := initial_core (by omega) fl
  let l := Cube.make (Track.rules (D:=withRoots T) rfl) valid
  obtain ⟨C,hl,tl⟩ := l.frames il (l.priority listCode)
  rw [←ey] at prep ml mr eq room rich45 maximal
  obtain ⟨d,ss,front,rear⟩ := cap_range il valid.toOrdered eq rich45 maximal cover short start
    under above early room
  have band : CushBand T Y v K F.length G.length C (d+1) (d+8) 1 := by
    have a := (ss.range (d+1) (by omega)).1
    have b := (ss.range (d+8) (by omega)).1
    have p := ss.block eq hl tl
    refine ⟨⟨a,front⟩,⟨b,rear⟩,⟨a.1,ss.pos,fun j l h => p.per _ (by omega) (by omega),
      fun j l h => p.eq _ (by omega) (by omega)⟩,?_⟩
    intro v' Y' C' one' l' base hl' tl'
    have p' := ss.mirror_block eq base hl' tl'
    exact ⟨b.reverse.1,ss.pos,fun j l h => p'.per _ (by omega) (by omega),
      fun j l h => p'.eq _ (by omega) (by omega)⟩
  obtain ⟨N,p,O,A,g,ix,word,h,tg,fw,bw,out⟩ := flex_ends one prep.output
    (show U.length+V.length ≤ (U++M++V).length by simp only [List.length_append];omega)
  have ct : Contact g l (Incoming.solve A n) := ⟨out⟩
  have slice : UnitSlice T Y v K F.length G.length C (d+1) (d+8) := by
    refine ⟨band,fun j hj => ⟨band.on j hj.1 hj.2,trivial⟩,?_⟩
    intro j lj hj
    exact ⟨trivial,(ss.move j (by omega) (by omega)).2⟩
  exact h.no_long_unit ix tg ct il hl tl lb prep word left right pre suf ml mr slice
    (fun z l e => core z (band.on z l.le e.le)) mix eq ss (by omega) (by omega) (by omega) structured

#print axioms Prepared.reject_long_cap
end Burnside253.Paths.Track
end

-- Burnside253/CapNoRich
section
-- SPDX-License-Identifier: GPL-3.0-only




namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

set_option maxHeartbeats 1500000 in
theorem no_rich_inside [Stable T] (mix : Mix T)
    (prep : Prepared T hn L E R U M V D)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft D L F) (mr : ¬ ReachesRight D R G)
    (structured : SplitCenter (nextRoots T hn) M)
    (ha : NewFree T a)
    (word : D=P++(List.replicate 111 a).flatten++Q)
    (late : P.length+90*a.length ≤ F.length) (early : F.length ≤ P.length+94*a.length)
    (room : F.length+8*a.length+G.length ≤ D.length ∨
      (∃ c, Selection.Root T k c ∧ FracPower c a ∧ F.length < P.length+93*a.length+c.length ∧
        P.length+101*a.length+G.length ≤ D.length) ∨
      F.length+7*a.length+G.length ≤ D.length ∧ OpposedStrong T a) :
    ¬∃ q I, Square.Rich (nextRoots T hn) D q I ∧ P.length < I.start ∧ I.stop < P.length+111*a.length := by
  rintro ⟨q,I,ri,l,h⟩
  obtain ⟨r,K,rk,lo,hi,top⟩ := heavy_cap ri l h
  have short := cap_short ha word rk lo hi
  obtain ⟨J,rj,small,beg,under,above⟩ := align_cap word late early rk short lo hi
  have pos := ha.1.length_pos
  have jl : P.length < J.start := by omega
  have jw := rj.width
  have jh : J.stop < P.length+111*a.length := by unfold Span.stop;omega
  rcases lt_or_ge (J.width+1) a.length with thin|broad
  · obtain ⟨L₁,R₁,j,e,l⟩ := power_phase ha word (J.start-1) (by omega) (by omega)
    have v : (a.rotate j).length=a.length := List.length_rotate _ _
    have good := ha.rotate hn j
    have maximal (d : ℕ) (I : Span) (hit : Square.Rich (nextRoots T hn) D d I)
        (inner : Orbit.inner L₁.length (a.rotate j).length I) : d ≤ r := by
      unfold Orbit.inner at inner
      exact top _ _ hit (by omega) (by omega)
    rcases room with full|⟨c,hc,fc,_,_⟩|⟨short,opp⟩
    · exact Prepared.reject_cap_thin (.inl mix) prep lb left right pre suf ml mr
        (by rw [v];exact full) e good structured rj maximal (by omega) under
        (by rw [v];exact above) (by unfold Span.stop;omega)
    · have := (rich_on_line ha word rj jl jh hc fc).1
      omega
    exact Prepared.reject_cap_opposed (.inl mix) prep lb left right pre suf ml mr
      (by rw [v];exact short) e good (opp.phase j) rj maximal (by omega) under
      (by rw [v];exact above) (by unfold Span.stop;omega)
  have full : J.start+21*r+8*a.length+G.length ≤ D.length := by
    rcases room with full|⟨c,hc,fc,near,wide⟩|⟨_,opp⟩
    · omega
    · obtain ⟨_,same,j,b,e⟩ := rich_on_line ha word rj jl jh hc fc
      have le : j ≤ 92 := by
        by_contra! bad
        have := Nat.mul_le_mul_right a.length (show 93 ≤ j by omega)
        unfold Span.stop at e
        omega
      have := Nat.mul_le_mul_right a.length le
      omega
    have := short_on_opposed ha word rj jl jh opp
    omega
  exact Prepared.reject_long_cap (.inl mix) prep lb left right pre suf ml mr full word
    structured rj top broad small beg under above early

#print axioms no_rich_inside
end Burnside253.Paths.WindowTurn
end

-- Burnside253/SoftOneExact
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! Refine the last preparation turn by applying literal erasure
whenever the excess contains a tenfold separator, in any phase.
Every remaining absorbed tail is then genuinely ten-free. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

def ThreeFree (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (M : Wd m) : Prop :=
  ∃ D J K, M=D++J++K ∧ Sec72.Free (nextRoots T one).set 10 D ∧
    Sec72.Free (nextRoots T one).set 10 J ∧ Sec72.Free (nextRoots T one).set 10 K

def SeamCuts (T : TowerFull m n 10 0 (k : ℕ∞)) (P u Q a L M R : Wd m) : Prop :=
  ∃ d₁ d₂ d₃ J e₁ e₂ e₃,
    u++invRev (d₂++J++e₁) = (List.replicate n a).flatten ∧
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 P Q (d₂++J++e₁)
      L d₁ d₂ d₃ J e₁ e₂ e₃ R ∧ M=d₃++J++e₃

def ExactShape (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (X Z U M V : Wd m) : Prop :=
  SoftFraction T M ∨ ThreeFree T one M ∨
  ∃ P x E y Q a i, P++x <+: X ∧ y++Q <:+ Z ∧ (Fits (roots (withRoots T) n) 62 E ∧
      ((x++E).length + 65*a.length ≤ n*a.length ∧
      (E++y).length + 65*a.length ≤ n*a.length)) ∧
    Selection.Root T k a ∧ x++E++y <+: (List.replicate i a).flatten ∧
    P++(x++E++y)++Q ∈ T.Can k ∧
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q ∧
    SeamCuts T P (x++E++y) Q a U M V

end Burnside253.Paths.Track
end
