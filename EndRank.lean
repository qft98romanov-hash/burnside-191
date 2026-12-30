module
public import DenseEnds
public import Stage31
public import Stage41
public import Stage43
public import Stage45
public import Stage48
public import Terminal

@[expose] public section

-- Burnside253/TerminalMargin
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Decided (fixedWords)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)}
    {F H R a S B c : Wd m}

private theorem old_period_small (hn : 1 ≤ n) (ha : NewFree T a)
    (hc : Selection.Root T k c) (run : FracPower c a)
    (thick : ¬QuietPowers T a 37) : 36*c.length < a.length := by
  by_contra! le
  apply thick
  intro d hd X fx gx
  by_contra! wide
  have root := (Selection.root_iff hn).mp hd
  have small := fresh_overlap hn root ha gx fx
  have pos := root.prim.length_pos
  obtain ⟨W,w,gw,len⟩ := long_inside (r:=11*d.length) (by omega) fx gx (by omega) (by omega)
  have fw := Sec72.fracPower_infix run w
  exact (double_read_zero hn root hc (by omega) gw fw).1.not_ge len

/-- Once the original period contains an old mark, an overlap excess
greater than one period can only occur on a single old line.
In the dense case this line has period less than one thirty-sixth. -/
theorem terminal_margin [Stable T] [Splice6 T] (mix : Mix T') (hn : n=191)
    (sel : Selection.UpTo T k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    (r : Ready T' (withRoots T') F H R a S)
    (thick : ¬QuietPowers T a 37)
    (late : 99*a.length < H.length+B.length)
    (alt : H.length ≤ 93*a.length ∨ LeftExcess T' F R a S H B 0) :
    7*H.length ≤ 652*a.length ∧ 41*a.length ≤ 7*B.length := by
  have na : NewFree T a := ⟨r.root.prim,r.root.red,fun j hj => by
    rw [←rels j hj];exact r.root.fresh j hj⟩
  have pa := na.1.length_pos
  by_cases high : 93*a.length < H.length
  swap
  · omega
  obtain ⟨X,Y,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,cut,hp,hq,hm,bad⟩ := alt.resolve_left high.not_ge
  rw [hn] at bad
  obtain ⟨Z,za,hit⟩ := r.root.short r.pos
  rw [can] at za
  have gate := dense_visible (by omega) na za hit (fun h => thick (quiet_to37 h)) 0
  rw [List.rotate_zero] at gate
  obtain ⟨c,hc,read,small⟩ := old_mark_excess (by omega) sel can rels mix
    r cut hp hq hm (by omega) gate
  have := old_period_small (by omega) na hc read thick
  omega

end Burnside253.Paths.WindowTurn
end

-- Burnside253/TerminalInsert
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Decided (fixedWords)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)}
    {F H R a S B b U V L P G W J K X Y Z D : Wd m}

private theorem insert_letters (d : ℕ)
    (r : Ready T (withRoots T) F H R a S)
    (can : F++H++Y ∈ T.Can k) :
    F++(List.replicate d a).flatten++H++Y ∈ T.Can k := by
  obtain ⟨Q,h⟩ := S44b.prefix_pow_comparable (List.prefix_refl (List.replicate 10 a).flatten)
    (show H <+: (List.replicate n a).flatten from ⟨S,r.eq⟩)
    (by rw [length_flatten_replicate];exact r.large)
  rw [←h,←List.append_assoc F,List.append_assoc _ Q] at can
  have t := T.ih11 k le_rfl a F (Q++Y) F (Q++Y) r.root.prim r.root.red r.root.fresh can can (d+10) (by omega)
  rw [←h]
  rw [flatten_replicate_add] at t
  simpa only [List.append_assoc] using t

private theorem insert_cls (old : T.can k ((F++X)++Z)=F++Y)
    (can : L++Y ∈ T.Can k) : T.can k ((L++X)++Z)=L++Y := by
  have base : T.toTower.cls k (F++X++Z)=T.toTower.cls k (F++Y) := by
    rw [←old,Tower.cls_can _ le_rfl]
  rw [List.append_assoc,Tower.cls_append _ _ F (X++Z),Tower.cls_append _ _ F Y] at base
  apply T.toTower.can_eq_of_cls_mem le_rfl can
  rw [List.append_assoc,Tower.cls_append _ _ L (X++Z),Tower.cls_append _ _ L Y]
  rw [mul_left_cancel base]

private theorem insert_left (bad : ¬ReachesLeft (F++X) (F++Y) (F++H)) :
    ¬ReachesLeft (L++X) (L++Y) (L++H) := by
  rintro ⟨P,l,r,deep⟩
  rw [List.length_append] at deep
  obtain ⟨W,w⟩ := List.prefix_of_prefix_length_le (List.prefix_append _ _) l (by omega)
  obtain ⟨A,h⟩ := l
  obtain ⟨C,g⟩ := r
  rw [←w,List.append_assoc] at h g
  rw [←w,List.length_append] at deep
  exact bad ⟨F++W,⟨A,by rw [List.append_assoc,List.append_cancel_left h]⟩,
    ⟨C,by rw [List.append_assoc,List.append_cancel_left g]⟩,
    by rw [List.length_append,List.length_append];omega⟩

private theorem insert_right (bad : ¬ReachesRight (F++X) Z G) (size : G.length < X.length) :
    ¬ReachesRight (L++X) Z G := by
  rintro ⟨P,l,r,deep⟩
  rcases le_total P.length X.length with h|h
  · exact bad ⟨P,(List.suffix_of_suffix_length_le l (List.suffix_append _ _) h).trans
      (List.suffix_append _ _),r,deep⟩
  exact bad ⟨X,List.suffix_append _ _,
    (List.suffix_of_suffix_length_le (List.suffix_append _ _) l h).trans r,size⟩

/- Insert complete copies at the same occurrence in the two canonical
words. The class equation is preserved by left translation, and the two
maximality tests see the original blocking letters. -/
set_option maxHeartbeats 1400000 in
theorem inserted_product [Stable T] (lb : 191 ≤ n) (odd : n%2=1)
    (sel : Selection.UpTo T k) (pos : 0 < k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    (d α : ℕ) (r : Ready T' (withRoots T') F H R a S)
    (sub : H++B++W <+: (List.replicate n a).flatten)
    (deep : 111*a.length+α*a.length ≤ d*a.length+H.length+B.length+W.length)
    (recov : ExactArm T' (F++H++R) (F++(H++B)) W b) (wide : 0<W.length) :
    ∃ X Z D L G P Q, X ∈ fixedWords T ∧ Z ∈ fixedWords T ∧
      Decided.rule227 lb T (X++Z) = D ∧ ¬ReachesLeft D X L ∧ ¬ReachesRight D Z G ∧
      D=P++(List.replicate 111 a).flatten++Q ∧ L.length+α*a.length=P.length+d*a.length+H.length ∧
      L.length+B.length+G.length=D.length := by
  obtain ⟨K,J,Y,u,v,_,_,eq,exactCut⟩ := recov
  let Z := invRev (K++invRev W++(J++Y))
  let G := W++invRev K
  let A := (List.replicate d a).flatten
  let L := F++A
  let Y₀ := H++B++W++invRev K
  have miss : ¬ReachesLeft (F++Y₀) (F++(H++R)) (F++H) := by
    rw [←List.append_assoc F H R]
    apply missed_left (K:=K) r sub wide
    simp only [Y₀,List.append_assoc]
  have stop : ¬ReachesRight (F++Y₀) Z G := by
    rintro ⟨P,h,t,up⟩
    apply up.not_ge
    apply exactCut P _ t
    simpa only [Y₀,List.append_assoc] using h
  have y : L++Y₀ ∈ T'.Can (k+1) := by
    have e : F++H++(B++W++invRev K) ∈ T'.Can (k+1) := by simpa only [List.append_assoc] using u
    simpa only [Y₀,L,A,List.append_assoc] using insert_letters d r e
  have p : T'.can (k+1) ((F++(H++R))++Z)=F++Y₀ := by
    simpa only [Z,Y₀,List.append_assoc] using recover_old u eq
  let P := F++(List.replicate α a).flatten
  obtain ⟨M,e⟩ := sub
  have pre : (List.replicate (α+111) a).flatten <+: A++(H++B++W) := by
    apply S44b.prefix_pow_comparable (List.prefix_refl _)
      (show A++(H++B++W) <+: (List.replicate (d+n) a).flatten from
        ⟨M,by rw [flatten_replicate_add,List.append_assoc,e]⟩)
    simp only [A,List.length_append,length_flatten_replicate,Nat.add_mul]
    omega
  obtain ⟨J,h⟩ := pre
  rw [flatten_replicate_add] at h
  refine ⟨L++(H++R),Z,L++Y₀,L++H,G,P,J++invRev K,?_,?_,?_,insert_left miss,
    insert_right stop ?_,?_,?_,?_⟩
  · rw [←can,←List.append_assoc]
    exact insert_letters d r r.can
  · rw [can] at v
    exact fixed_rev146 (by omega) v
  · rw [←near_rule lb odd sel pos can rels]
    exact insert_cls p y
  · have := r.large
    have := r.root.prim.length_pos
    simp only [Y₀,G,List.length_append]
    omega
  · have ex := congrArg (fun X : Wd m => F++X++invRev K) h.symm
    simpa only [L,P,Y₀,List.append_assoc] using ex
  · simp only [L,P,A,List.length_append,length_flatten_replicate]
    omega
  simp only [Y₀,G,List.length_append]
  omega

end Burnside253.Paths.WindowTurn
end

-- Burnside253/CapRank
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

variable {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)}

def NoHush (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) : Prop :=
  ∀ {L E R U M V D X Z P F G a Q : Wd m},
    Prepared T one L E R U M V D → X ∈ fixedWords T → Z ∈ fixedWords T →
    L <+: X → R <:+ Z →
    ¬ ReachesLeft D L F → ¬ ReachesRight D R G →
    QuietCenter T one M → CheapInput T one X Z (U++M++V) →
    NewFree T a → D=P++(List.replicate 111 a).flatten++Q →
    P.length+90*a.length ≤ F.length → F.length ≤ P.length+94*a.length →
    F.length+6*a.length+G.length ≤ D.length →
    (∀ {pos : 1 ≤ n} {q I}, Square.Rich (nextRoots T pos) D q I →
      P.length < I.start → I.stop < P.length+111*a.length → False) → False

set_option maxHeartbeats 1400000 in
theorem narrow_rank {α : ℕ} [Stable T] [Splice6 T] (mix : Mix T) (lb : 191 ≤ n) (odd : n%2=1) (hn : n=191)
    (sel : Selection.UpTo T k) (pos : 0<k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    (oldProduct : QuietClear T lb)
    (split : PreviousProduct T lb) (finish : NoHush T (by omega))
    (r : Ready T' (withRoots T') F H R a S)
    (sub : H++B++W <+: (List.replicate n a).flatten)
    (large : 110*a.length+α*a.length < H.length+B.length+W.length)
    (hb : Selection.Root T' (k+1) b) (lt : a.length < b.length)
    (recov : ExactArm T' (F++H++R) (F++(H++B)) W b)
    (late : 89*a.length+α*a.length ≤ H.length) (early : H.length ≤ 93*a.length+α*a.length)
    (wide : 0<W.length) (gap : 7*a.length < B.length)
    (alt : CapRoom T T' F H R a S B α) : False := by
  obtain ⟨X,Z,D,A,G,P,Q,x,z,val,left,right,w,front,room⟩ :=
    inserted_product lb odd sel pos can rels 1 α r sub (by omega) recov wide
  have ha : NewFree T a := ⟨r.root.prim,r.root.red,fun j hj => by
    rw [←rels j hj];exact r.root.fresh j hj⟩
  have len : P.length+90*a.length ≤ A.length := by omega
  have top : A.length ≤ P.length+94*a.length := by omega
  obtain ⟨L,E,R',U,M,V,pre,suf,prep,structured,win⟩ := oldProduct X Z x z
  rw [val] at prep
  have ml : ¬ReachesLeft D L A := by
    rintro ⟨Y,h,u,e⟩
    exact left ⟨Y,h,u.trans pre,e⟩
  have mr : ¬ReachesRight D R' G := by
    rintro ⟨Y,h,u,e⟩
    exact right ⟨Y,h,u.trans suf,e⟩
  apply finish prep x z pre suf ml mr structured win ha w len top (by omega)
  intro pos' q I ri lo hi
  obtain ⟨A',B',C',U',M',V',pr,sf,t,shape⟩ := split X Z x z
  rw [val] at t
  have miss : ¬ReachesLeft D A' A := by
    rintro ⟨Y,h,u,e⟩
    exact left ⟨Y,h,u.trans pr,e⟩
  have stop : ¬ReachesRight D C' G := by
    rintro ⟨Y,h,u,e⟩
    exact right ⟨Y,h,u.trans sf,e⟩
  apply no_rich_inside mix t lb x z pr sf miss stop shape ha w len top _ ⟨_,_,ri,lo,hi⟩
  rcases alt with eight|opp|⟨late',sum,excess⟩
  · exact .inl (by omega)
  · exact .inr (.inr ⟨by omega,opp⟩)
  obtain ⟨X',Y',L',d₁,d₂,d₃,V',e₁,e₂,e₃,R'',P',Q',cut,hp,hq,hm,bad⟩ := excess
  rw [hn,Nat.mul_assoc] at bad
  have nextMix : Mix T' := mix.promote lb odd sel pos can rels
  obtain ⟨c,hc,read,small⟩ := old_line_excess lb sel can rels nextMix
    r cut hp hq hm (by omega) w ri lo hi
  exact .inr (.inl ⟨c,hc,read,by omega,by omega⟩)

#print axioms narrow_rank

set_option maxHeartbeats 1400000 in
theorem terminal_rank [Stable T] [ForkActive T] [Splice6 T] (mix : Mix T)
    (lb : 191 ≤ n) (odd : n%2=1) (hn : n=191)
    (sel : Selection.UpTo T k) (pos : 0 < k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    (oldProduct : QuietClear T lb) (split : PreviousProduct T lb)
    (r : Ready T' (withRoots T') F H R a S)
    (sub : H++B++W++E <+: (List.replicate n a).flatten)
    (first : 109*a.length < H.length+B.length+W.length)
    (last : 119*a.length < H.length+B.length+W.length+E.length)
    (hb : Selection.Root T' (k+1) b) (lt : a.length < b.length)
    (recov : ClosedArm T' (F++H++R) (F++(H++B)) W b E)
    (wide : 6*a.length < W.length) (short : B.length < 10*a.length) (endp : 9*a.length ≤ E.length)
    (alt : H.length ≤ 93*a.length ∨ 10*a.length < W.length ∨ LeftExcess T' F R a S H B 0) : False := by
  have ready := recov.exactArm
  obtain ⟨K,J,Y,old,_,_,_,_,_,endCut⟩ := recov
  obtain ⟨size,thick,calm⟩ := terminal_pair mix lb odd sel pos can rels split r.root hb lt
    ⟨n,sub.isInfix⟩ (by rw [List.length_append];omega) endp wide old endCut
  have ha : NewFree T a := ⟨r.root.prim,r.root.red,fun j hj => by
    rw [←rels j hj];exact r.root.fresh j hj⟩
  have nextMix : Mix T' := mix.promote lb odd sel pos can rels
  obtain ⟨early,enough⟩ := terminal_margin (B:=B) nextMix hn sel can rels r thick
    (by omega) (alt.imp_right (fun e => e.resolve_left size.not_gt))
  obtain ⟨X,Z,D,A,G,P,Q,x,z,val,left,right,w,front,room⟩ :=
    inserted_product lb odd sel pos can rels 2 0 r ((List.prefix_append _ E).trans sub)
      (by omega) ready (by omega)
  obtain ⟨L,E₀,R',U,M,V,pre,suf,prep,structured,win⟩ := oldProduct X Z x z
  rw [val] at prep
  have ml : ¬ReachesLeft D L A := by
    rintro ⟨Y,h,u,e⟩
    exact left ⟨Y,h,u.trans pre,e⟩
  have mr : ¬ReachesRight D R' G := by
    rintro ⟨Y,h,u,e⟩
    exact right ⟨Y,h,u.trans suf,e⟩
  exact hush_dense prep lb x z pre suf ml mr structured win ha w (by omega) (by omega)
    (by omega) (by intro hn₀ q I ri lo hi;exact calm w ri lo hi) thick

#print axioms terminal_rank
end Burnside253.Paths.WindowTurn
end
