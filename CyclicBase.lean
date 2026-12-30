module
public import Foundations

@[expose] public section

-- Burnside253/Descent
section
/-
Integer cyclic descent for the step from the previous rank to the next.
The word is a literal list, and cuts are cuts in this list. Import Std only.
The energy is a maximum over disjoint intervals, with FLOOR rounding.
The proof of the cut estimate follows the strategy of Burnside367.Packing.
-/

namespace Burnside253.Descent

variable {α : Type}

def copies (w : List α) (i : Nat) := (List.replicate i w).flatten

theorem copies_zero (w : List α) : copies w 0 = [] := by simp [copies]

theorem copies_step (w : List α) (i : Nat) : copies w (i+1) = w ++ copies w i := by
  simp [copies, List.replicate_succ]

theorem copies_add (w : List α) (i j : Nat) :
    copies w (i+j) = copies w i ++ copies w j := by
  induction i with
  | zero => simp [copies_zero]
  | succ i h => rw [Nat.succ_add, copies_step, copies_step, h, List.append_assoc]

theorem copies_len (w : List α) (i : Nat) : (copies w i).length = i*w.length := by
  induction i with
  | zero => simp [copies_zero]
  | succ i h => rw [copies_step, List.length_append, h, Nat.succ_mul, Nat.add_comm]

def Periodic (p : Nat) (X : List α) : Prop :=
  ∀ j, j+p < X.length → X[j]? = X[j+p]?

/-- The input is a family of readings on the current periodic lines, including
all phases. The last field is the consequence of root selection (IH 5). -/
structure Lines (α : Type) where
  read : Nat → List α → Prop
  pos : ∀ {p X}, read p X → 0 < p
  sub : ∀ {p X Y}, read p Y → X <:+: Y → read p X
  per : ∀ {p X}, read p X → Periodic p X
  overlap : ∀ {p d X}, read p X → read d X →
    11 * min p d ≤ X.length → p = d

variable {S : Lines α} {X Y Z : List α} {i j k p q : Nat}

/-- Every current reading in X has length at most t times its period. -/
def Thin (S : Lines α) (t : Nat) (X : List α) : Prop :=
  ∀ {d U}, S.read d U → U <:+: X → U.length ≤ t*d

theorem Thin.sub (h : Thin S i X) (sub : Y <:+: X) : Thin S i Y :=
  fun r a => h r (a.trans sub)

theorem Thin.join (a : Thin S i X) (b : Thin S j Y) : Thin S (i+j) (X++Y) := by
  intro d U r e
  rw [Nat.add_mul]
  rcases List.infix_append_iff.mp e with h|h|⟨A,B,rfl,l,z⟩
  · have := a r h; omega
  · have := b r h; omega
  · rw [List.length_append]
    exact Nat.add_le_add (a (S.sub r List.infix_append_left) l.isInfix)
      (b (S.sub r List.infix_append_right) z.isInfix)

/-- A positive block earns k exactly up to floor(length/p)-20, because
(k+20)*p ≤ length. No arithmetic over the reals or common denominator. -/
inductive Pack (S : Lines α) : List α → Nat → Prop
  | empty (X : List α) : Pack S X 0
  | piece {X : List α} {p k : Nat} (r : S.read p X) (h : (k+20)*p ≤ X.length) : Pack S X k
  | join {X Y : List α} {i j : Nat} : Pack S X i → Pack S Y j → Pack S (X++Y) (i+j)

theorem Pack.bound (e : Pack S X k) : k ≤ X.length := by
  induction e with
  | empty => omega
  | @piece _ p k r h => have := Nat.le_mul_of_pos_right (k+20) (S.pos r); omega
  | join _ _ l r => rw [List.length_append]; omega

theorem largest (P : Nat → Prop) (h₀ : P 0) (n : Nat) :
    ∃ k, P k ∧ ∀ j, P j → j ≤ n → j ≤ k := by
  induction n with
  | zero => exact ⟨0, h₀, fun _ _ h => h⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨n+1,h,fun _ _ t => t⟩
    obtain ⟨k, hk, hm⟩ := ih
    refine ⟨k, hk, fun j hj h' => hm j hj ?_⟩
    have : j ≠ n+1 := by intro e; exact h (e ▸ hj)
    omega

noncomputable def energy (S : Lines α) (X : List α) : Nat :=
  Classical.choose (largest (Pack S X) (.empty _) X.length)

theorem optimum (S : Lines α) (X : List α) : Pack S X (energy S X) :=
  (Classical.choose_spec (largest (Pack S X) (.empty _) X.length)).1

theorem Pack.le (e : Pack S X k) : k ≤ energy S X :=
  (Classical.choose_spec (largest (Pack S X) (.empty _) X.length)).2 k e e.bound

theorem add (S : Lines α) (X Y : List α) :
    energy S X + energy S Y ≤ energy S (X++Y) :=
  (Pack.join (optimum S X) (optimum S Y)).le

theorem mono (S : Lines α) (e : X <:+: Y) : energy S X ≤ energy S Y := by
  obtain ⟨L,R,rfl⟩ := e
  have := add S L X
  have := add S (L++X) R
  omega

theorem read_le (r : S.read p X) : X.length < (energy S X + 21)*p := by
  apply Nat.lt_of_not_ge
  intro h
  have e : Pack S X (energy S X+1) := .piece r h
  exact Nat.not_succ_le_self _ e.le

theorem Thin.zero (h : Thin S i X) (hi : i ≤ 20) : energy S X = 0 := by
  suffices aux : ∀ {W : List α} {k}, Pack S W k → Thin S i W → k = 0 from
    aux (optimum S X) h
  intro W k e
  induction e with
  | empty => exact fun _ => rfl
  | @piece W p k r l =>
    intro t
    have b := t r List.infix_rfl
    by_cases hk : k = 0
    · exact hk
    have := Nat.mul_lt_mul_of_pos_right (show i < k+20 by omega) (S.pos r)
    omega
  | join _ _ u v =>
    intro t
    rw [u (t.sub List.infix_append_left), v (t.sub List.infix_append_right)]

def Cut (S : Lines α) (c : Nat) (X Y : List α) : Prop :=
  c = 21 ∨ Thin S c X ∨ Thin S c Y

theorem Cut.sub {c} (h : Cut S c X Y) {A B} (l : A <:+: X) (r : B <:+: Y) :
    Cut S c A B := by
  rcases h with h|h|h
  · exact .inl h
  · exact .inr (.inl (h.sub l))
  · exact .inr (.inr (h.sub r))

private theorem cut_pack (e : Pack S Z k) {c} :
    ∀ X Y, Z = X ++ Y → Cut S c X Y → k ≤ energy S X + energy S Y + c := by
  induction e with
  | empty => intros; omega
  | @piece W p k r hl =>
    rintro X Y rfl h
    have a := S.sub r (List.infix_append_left (l₁ := X))
    have b := S.sub r (List.infix_append_right (l₂ := Y))
    have l := read_le a
    have t := read_le b
    rw [List.length_append] at hl
    apply Nat.le_of_not_gt
    intro bad
    have := Nat.mul_le_mul_right p (show energy S X + energy S Y + c + 21 ≤ k+20 by omega)
    simp only [Nat.add_mul] at this l t hl
    rcases h with h|h|h
    · subst c; omega
    · have := h a List.infix_rfl; omega
    · have := h b List.infix_rfl; omega
  | @join A B u v ea eb ha hb =>
    intro X Y e h
    rcases List.append_eq_append_iff.mp e with ⟨T,rfl,t⟩|⟨T,t,rfl⟩
    · have := hb T Y t (h.sub List.infix_append_right List.infix_rfl)
      have := add S A T
      have := ea.le
      omega
    · have := ha X T t (h.sub List.infix_rfl List.infix_append_left)
      have := add S T B
      have := eb.le
      omega

theorem cut {c} (h : Cut S c X Y) : energy S (X++Y) ≤ energy S X + energy S Y + c :=
  cut_pack (optimum S (X++Y)) X Y rfl h

theorem Thin.left (h : Thin S i X) (hi : i ≤ 20) (Y) :
    energy S (X++Y) ≤ energy S Y+i := by
  have := cut (Y := Y) (S := S) (X := X) (c := i) (.inr (.inl h))
  rw [h.zero hi] at this
  omega

theorem Thin.right (h : Thin S i Y) (hi : i ≤ 20) (X) :
    energy S (X++Y) ≤ energy S X+i := by
  have := cut (Y := Y) (S := S) (X := X) (c := i) (.inr (.inr h))
  rw [h.zero hi] at this
  omega

/- A segment of length at least one period fixes both extensions. -/
theorem Periodic.reverse (h : Periodic p X) : Periodic p X.reverse := by
  intro j hj
  rw [List.length_reverse] at hj
  rw [List.getElem?_reverse (by omega), List.getElem?_reverse hj]
  have e := h (X.length-1-(j+p)) (by omega)
  rw [show X.length-1-(j+p)+p = X.length-1-j by omega] at e
  exact e.symm

theorem Periodic.pref (h : Periodic p X) (t : Y <+: X) : Periodic p Y := by
  obtain ⟨Z,rfl⟩ := t
  intro j hj
  have e := h j (by rw [List.length_append]; omega)
  rw [List.getElem?_append_left (by omega), List.getElem?_append_left hj] at e
  exact e

private theorem extension {V A B : List α} (hp : 0 < p) (hv : p ≤ V.length)
    (a : Periodic p (V++A)) (b : Periodic p (V++B)) (l : A.length ≤ B.length) :
    A <+: B := by
  have eq : ∀ j, j < (V++A).length → (V++A)[j]? = (V++B)[j]? := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      by_cases e : j < V.length
      · rw [List.getElem?_append_left e, List.getElem?_append_left e]
      have hj' : j < (V++B).length := by simp only [List.length_append] at *; omega
      have ha := a (j-p) (by omega)
      have hb := b (j-p) (by omega)
      rw [Nat.sub_add_cancel (by omega : p ≤ j)] at ha hb
      exact ha.symm.trans ((ih (j-p) (by omega) (by omega)).trans hb)
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem (by simp [l])
  intro j hj ht
  have e := eq (V.length+j) (by rw [List.length_append]; omega)
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by omega)] at e
  rw [List.getElem_take]
  exact Option.some.inj e

/-- The common p letters after the left edge determine its suffix.
The last hypothesis follows by old IH 9 from the equivalence of the two edges. -/
private theorem left_edge {D V F L U R A : List α} (hp : 0 < p)
    (hw : L ++ U ++ R = D ++ V ++ F) (hv : p ≤ V.length)
    (hU : Periodic p U) (hA : Periodic p (A++V))
    (long : 21*p ≤ U.length)
    (thin : ∀ {T}, T <:+: U → T <:+: D → T.length ≤ 10*p)
    (limit : A <:+ D → D.length ≤ A.length) :
    D.length ≤ L.length + A.length := by
  apply Nat.le_of_not_gt
  intro bad
  rw [List.append_assoc, List.append_assoc] at hw
  rcases List.append_eq_append_iff.mp hw with ⟨E,d,e⟩ | ⟨E,d,_⟩
  · have len := congrArg List.length d
    rw [List.length_append] at len
    have de : E <:+ D := ⟨L,d.symm⟩
    rcases List.append_eq_append_iff.mp e with ⟨T,t,_⟩ | ⟨T,t,t'⟩
    · have h := thin List.infix_rfl ((show U <:+: E from ⟨[],T,t.symm⟩).trans de.isInfix)
      omega
    have he := thin (show E <:+: U from ⟨[],T,t.symm⟩) de.isInfix
    have lt := congrArg List.length t
    rw [List.length_append] at lt
    have same : V.take p = T.take p := by
      have e' := congrArg (List.take p) t'
      rw [List.take_append_of_le_length hv, List.take_append_of_le_length (by omega)] at e'
      exact e'
    have pe : Periodic p (E ++ V.take p) := by
      rw [same]
      exact hU.pref ⟨T.drop p,by rw [List.append_assoc, List.take_append_drop, ← t]⟩
    have pa : Periodic p (A ++ V.take p) :=
      hA.pref ⟨V.drop p,by rw [List.append_assoc, List.take_append_drop]⟩
    have pr := pa.reverse
    have qr := pe.reverse
    rw [List.reverse_append] at pr qr
    have suf : A <:+ E := List.reverse_prefix.mp
      (extension hp (by rw [List.length_reverse,List.length_take];omega) pr qr
        (by simp only [List.length_reverse];omega))
    have := limit (suf.trans de)
    omega
  · have len := congrArg List.length d
    rw [List.length_append] at len
    omega

/-- Any interval across three pieces splits into at most three subintervals.
Meeting both outside pieces forces inclusion of the entire middle. -/
private theorem splitThree {U A V B : List α} (h : U <:+: A++V++B) :
    ∃ l m r, U = l++m++r ∧ l <:+: A ∧ m <:+: V ∧ r <:+: B ∧
      (l=[] ∨ r=[] ∨ m=V) := by
  rw [List.append_assoc] at h
  rcases List.infix_append_iff.mp h with x|x|⟨l,t,rfl,hl,⟨s,ht⟩⟩
  · exact ⟨U,[],[],by simp,x,List.nil_infix,List.nil_infix,.inr (.inl rfl)⟩
  · rcases List.infix_append_iff.mp x with y|y|⟨m,r,rfl,z,w⟩
    · exact ⟨[],U,[],by simp,List.nil_infix,y,List.nil_infix,.inl rfl⟩
    · exact ⟨[],[],U,rfl,List.nil_infix,List.nil_infix,y,.inl rfl⟩
    · exact ⟨[],m,r,rfl,List.nil_infix,z.isInfix,w.isInfix,.inl rfl⟩
  · rcases List.append_eq_append_iff.mp ht with ⟨s',e,_⟩|⟨r,e,e'⟩
    · exact ⟨l,t,[],by simp,hl.isInfix,⟨[],s',e.symm⟩,List.nil_infix,.inr (.inl rfl)⟩
    · exact ⟨l,V,r,by rw [e,List.append_assoc],hl.isInfix,List.infix_rfl,
        ⟨[],s,e'.symm⟩,.inr (.inr rfl)⟩

private theorem same_period {U A V B : List α} {d} (hv : S.read p V)
    (ht : 11*p ≤ V.length) (l : Thin S 10 A) (r : Thin S 10 B)
    (sub : U <:+: A++V++B) (hu : S.read d U) (long : 21*d ≤ U.length) :
    d = p := by
  obtain ⟨L,M,R,rfl,a,b,c,h⟩ := splitThree sub
  have hd := S.sub hu (List.infix_append L M R)
  have hL := l (S.sub hu (List.infix_append_of_infix_left List.infix_append_left)) a
  have hR := r (S.sub hu List.infix_append_right) c
  apply S.overlap hd (S.sub hv b)
  rw [List.length_append,List.length_append] at long
  rcases h with h|h|h <;> subst_vars <;> (try simp only [List.length_nil] at long) <;> omega

def Window (S : Lines α) (W : List α) (p a b : Nat) : Prop :=
  ∀ {d L X R}, L++X++R = W → S.read d X → 21*d ≤ X.length →
    d = p ∧ a ≤ L.length ∧ b ≤ R.length

/-- Bounding the total contribution in a common window. -/
theorem Pack.in_window {W : List α} {a b} (e : Pack S X k) (win : Window S W p a b) :
    ∀ L R : List α, L++X++R = W →
    k = 0 ∨ (k+20)*p + max a L.length + max b R.length ≤ W.length := by
  induction e with
  | empty => exact fun _ _ _ => .inl rfl
  | @piece U d k r h =>
    intro L R eq
    by_cases hz : k=0
    · exact .inl hz
    have hl := Nat.mul_le_mul_right d (show 21 ≤ k+20 by omega)
    obtain ⟨rfl,ha,hb⟩ := win eq r (by omega)
    have m := congrArg List.length eq
    simp only [List.length_append] at m
    right; omega
  | @join U V i j _ _ ih jh =>
    intro L R eq
    have l := ih L (V++R) (by simpa only [List.append_assoc] using eq)
    have r := jh (L++U) R (by simpa only [List.append_assoc] using eq)
    have m := congrArg List.length eq
    simp only [List.length_append] at l r m
    rcases l with l|l <;> rcases r with r|r
    · omega
    · subst i; rw [Nat.zero_add]; right; omega
    · subst j; rw [Nat.add_zero]; right; omega
    · simp only [Nat.add_mul] at l r ⊢
      right; omega

/-- The alternatives of the subword lemma. The two one-way implications in
the first branch are the cancellation test from old IH 9. The other branch
admits any partition into two pieces each thin with parameter 20. -/
def Trim (S : Lines α) (X Y : List α) : Prop :=
  (∃ A V B D F, X=A++V++B ∧ Y=D++V++F ∧
   Thin S 10 A ∧ Thin S 10 B ∧ Thin S 10 D ∧ Thin S 10 F ∧
   (A <:+ D → D.length ≤ A.length) ∧ (B <+: F → F.length ≤ B.length)) ∨
  (Thin S 20 X ∧ ∃ L R, Y=L++R ∧ Thin S 20 L ∧ Thin S 20 R)

theorem Trim.bound (t : Trim S X Y) : energy S Y ≤ energy S X + 20 := by
  rcases t with ⟨A,V,B,D,F,rfl,rfl,_,_,d,f,_,_⟩|⟨_,L,R,rfl,l,r⟩
  · have := mono S (List.infix_append A V B)
    have := d.left (by decide) V
    have := f.right (by decide) (D++V)
    omega
  · have := l.left (by decide) R
    have := r.zero (by decide)
    omega

/-- No increase for an arbitrary segment of a periodic line. -/
theorem Trim.line_exact (t : Trim S X Y) (r : S.read p X) (lo : 31*p ≤ X.length) :
    (energy S Y + 20)*p ≤ X.length := by
  have hp := S.pos r
  rcases t with ⟨A,V,B,D,F,rfl,rfl,a,b,d,f,la,lb⟩|⟨x,_⟩
  · have rv := S.sub r (List.infix_append A V B)
    have ra := S.sub r List.infix_append_left
    have rb : S.read p (V++B) := S.sub r (by rw [List.append_assoc]; exact List.infix_append_right)
    rw [List.length_append, List.length_append] at lo ⊢
    have ha := a (S.sub ra List.infix_append_left) List.infix_rfl
    have hb := b (S.sub r List.infix_append_right) List.infix_rfl
    have hv : 11*p ≤ V.length := by omega
    let m := D.length-A.length
    let n := F.length-B.length
    have win : Window S (D++V++F) p m n := by
      intro u L U R e read long
      have eq := same_period rv hv d f ⟨L,R,e⟩ read long
      subst u
      refine ⟨rfl, ?_, ?_⟩
      · exact Nat.sub_le_iff_le_add.mpr
          (left_edge hp e (by omega) (S.per read) (S.per ra) long
            (fun hu ht => d (S.sub read hu) ht) la)
      · have er := congrArg List.reverse e
        simp only [List.reverse_append, ← List.append_assoc] at er
        have br := (S.per rb).reverse
        rw [List.reverse_append] at br
        have z := left_edge hp er (by rw [List.length_reverse]; omega)
          (S.per read).reverse br (by rw [List.length_reverse]; omega)
          (fun {T} hu ht => by
            have u' : T.reverse <:+: U := by simpa using hu.reverse
            have t' : T.reverse <:+: F := by simpa using ht.reverse
            simpa using f (S.sub read u') t')
          (fun h => by simpa using lb (List.reverse_suffix.mp h))
        simp only [List.length_reverse] at z
        unfold n
        omega
    have res := (optimum S (D++V++F)).in_window win [] [] (by simp)
    simp only [List.length_append,List.length_nil,m,n] at res
    rcases res with z|z
    · rw [z, Nat.zero_add]; omega
    · omega
  · have := x r List.infix_rfl
    omega

theorem Trim.line (t : Trim S X Y) (r : S.read p X) (lo : 31*p ≤ X.length)
    (hi : X.length ≤ q*p) : energy S Y + 20 ≤ q :=
  Nat.le_of_mul_le_mul_right (Nat.le_trans (t.line_exact r lo) hi) (S.pos r)

end Burnside253.Descent
end

-- Burnside253/Geometry
section
/-
Periodic readings and endpoint repair. All intervals are half-open in letter
positions. "Line" fixes the phase relative to the ambient word. No quotient
group or rank construction is assumed in the combinatorial lemmas.
-/


namespace Burnside253.Geometry

variable {α : Type}

structure Line (α : Type) where
  letter : Nat → α
  p : Nat
  pos : 0 < p
  periodic : ∀ i, letter (i+p) = letter i
  least : ∀ q, 0 < q → (∀ i, letter (i+q) = letter i) → p ≤ q

def Match (x y : Line α) (s n : Nat) : Prop :=
  ∀ i, s ≤ i → i < s+n → x.letter i = y.letter i

theorem Match.symm {x y : Line α} {s n} (h : Match x y s n) : Match y x s n :=
  fun i hi he => (h i hi he).symm

theorem Match.inside {x y : Line α} {s n a m} (h : Match x y s n)
    (ha : s ≤ a) (hb : a+m ≤ s+n) : Match x y a m :=
  fun i hi he => h i (by omega) (by omega)

theorem Line.ext {x y : Line α} (h : ∀ i, x.letter i = y.letter i) : x = y := by
  have hs : x.p ≤ y.p := x.least _ y.pos fun i => by
    rw [h, y.periodic, h]
  have ht : y.p ≤ x.p := y.least _ x.pos fun i => by
    rw [← h, x.periodic, ← h]
  have hp : x.p = y.p := by omega
  have hh := funext h
  cases x
  cases y
  simp_all

/-- Propagate equality on an infinite tail backwards, without an lcm. -/
theorem eq_of_tail {x y : Line α} {s : Nat}
    (h : ∀ i, s ≤ i → x.letter i = y.letter i) : x = y := by
  apply Line.ext
  have hp := x.pos
  have hq := y.pos
  suffices aux : ∀ d i : Nat, s-i ≤ d → x.letter i = y.letter i from
    fun i => aux (s-i) i (by omega)
  intro d
  induction d with
  | zero => exact fun i hi => h i (by omega)
  | succ d ih =>
    intro i hi
    calc
      x.letter i = x.letter (i+x.p) := (x.periodic i).symm
      _ = y.letter (i+x.p) := ih _ (by omega)
      _ = y.letter (i+x.p+y.p) := (y.periodic _).symm
      _ = x.letter (i+x.p+y.p) := (ih _ (by omega)).symm
      _ = x.letter (i+y.p) := by rw [Nat.add_right_comm, x.periodic]
      _ = y.letter (i+y.p) := ih _ (by omega)
      _ = y.letter i := y.periodic _

/-- Elementary p+q periodicity lemma for primitive, phased streams.
No hypothesis on the rank of the roots is used. -/
theorem eq_of_sum {x y : Line α} {s n} (h : Match x y s n)
    (hlen : x.p+y.p ≤ n) : x = y := by
  apply eq_of_tail (s := s)
  have hp := x.pos
  have hq := y.pos
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hsmall : i < s+n
    · exact h i hi hsmall
    let k := i-x.p-y.p
    have eq : k+x.p+y.p = i := by unfold k; omega
    have eq' : k+y.p+x.p = i := by omega
    have hk : s ≤ k := by unfold k; omega
    calc
      x.letter i = x.letter (k+y.p) := by rw [← eq', x.periodic]
      _ = y.letter (k+y.p) := ih _ (by omega) (by omega)
      _ = y.letter k := y.periodic _
      _ = x.letter k := (ih _ (by omega) hk).symm
      _ = x.letter (k+x.p) := (x.periodic k).symm
      _ = y.letter (k+x.p) := ih _ (by omega) (by omega)
      _ = y.letter i := by rw [← eq, y.periodic]

theorem eq_of_one {x y : Line α} {s n} (h : Match x y s n)
    (heq : x.p = y.p) (hlen : x.p ≤ n) : x = y := by
  apply eq_of_tail (s := s)
  have hp := x.pos
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hsmall : i < s+n
    · exact h i hi hsmall
    let k := i-x.p
    have eq : k+x.p = i := by unfold k; omega
    rw [← eq, x.periodic, ih k (by omega) (by omega), heq, y.periodic]

/-- Current roots, closed under phase shifts in the sense that the
exclusion holds starting at any letter in either line. This is the
single-rank consequence of conditions 1 and 3 on root selection. -/
structure Family (α : Type) where
  current : Line α → Prop
  exclude : ∀ {x y}, current x → current y → 10*x.p ≤ y.p →
    ∀ s t, ¬ (∀ j, j < 10*x.p → x.letter (s+j) = y.letter (t+j))

variable {x y z : Line α} {S : Family α}

theorem overlap (hx : S.current x) (hy : S.current y) (hne : x ≠ y)
    {s n} (h : Match x y s n) :
    n < 11*x.p ∧ n < x.p + y.p ∧ (x.p = y.p → n < x.p) := by
  have hsum : n < x.p + y.p := by
    apply Nat.lt_of_not_ge
    exact fun hle => hne (eq_of_sum h hle)
  refine ⟨?_, hsum, fun e => Nat.lt_of_not_ge fun hle => hne (eq_of_one h e hle)⟩
  apply Nat.lt_of_not_ge
  intro hle
  apply S.exclude hx hy (by omega) s s
  exact fun j hj => h _ (by omega) (by omega)

/-- The presence of ten copies of x on y recurs in every window
of length y.p + 10*x.p - 1. The phase of x need not be aligned to y. -/
theorem recur_block {s} (h : Match x y s (10*x.p)) (a : Nat) :
    ∃ r, a ≤ r ∧ r < a+y.p ∧ ∀ j, j < 10*x.p → x.letter (s+j) = y.letter (r+j) := by
  have hp := y.pos
  induction a with
  | zero =>
    let ok := fun r => ∀ j, j < 10*x.p → x.letter (s+j) = y.letter (r+j)
    have hs : ok s := fun j hj => h _ (by omega) (by omega)
    suffices aux : ∀ b, ok b → ∃ r, 0 ≤ r ∧ r < 0+y.p ∧ ok r from aux s hs
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro hb
      by_cases hsmall : b < y.p
      · exact ⟨b, by omega, by omega, hb⟩
      apply ih (b-y.p) (by omega)
      intro j hj
      rw [hb j hj, ← y.periodic (b-y.p+j)]
      congr 1
      omega
  | succ a ih =>
    obtain ⟨r, ha, hr, he⟩ := ih
    by_cases hnext : a < r
    · exact ⟨r, by omega, by omega, he⟩
    refine ⟨r+y.p, by omega, by omega, fun j hj => ?_⟩
    rw [he j hj, Nat.add_right_comm r y.p j, y.periodic]

theorem special_period (hx : S.current x) (hy : S.current y) (hne : x ≠ y)
    {s} (h : Match x y s (10*x.p)) :
    9*x.p < y.p ∧ y.p < 10*x.p ∧ 9*(y.p+10*x.p) < 19*y.p := by
  have hs := (overlap hx hy hne h).2.1
  have hq : y.p < 10*x.p := Nat.lt_of_not_ge fun bad =>
    S.exclude hx hy bad s s (fun j hj => h _ (by omega) (by omega))
  omega

/-- The strict overlap bound saves one letter even when the periods
`y.p` and `z.p` differ. -/
theorem special_overlap (hx : S.current x) (hz : S.current z) (hne : y ≠ z)
    {s a n} (h : Match x y s (10*x.p)) (h' : Match y z a n) :
    n+1 < y.p + 10*x.p := by
  apply Nat.lt_of_not_ge
  intro hlen
  obtain ⟨r,hr,hr',hcopy⟩ := recur_block h a
  have hz' : z.p < 10*x.p := by
    apply Nat.lt_of_not_ge
    intro hz'
    apply S.exclude hx hz hz' s r
    exact fun j hj => (hcopy j hj).trans (h' _ (by omega) (by omega))
  exact hne (eq_of_sum h' (by omega))

/-- Reflection on one period. Its first floor(t/2)+1 letters cannot
agree with the inverse reflected stream. Any phase is represented by
a reflection t ∈ [0,p) relative to the start s. For j>t the reflection
would wrap around, but the contradiction is already before that. -/
theorem opposite {inv : α → α} (hnofix : ∀ c, inv c ≠ c)
    (hred : ∀ i, inv (x.letter i) ≠ x.letter (i+1))
    {s n t : Nat} (ht : t < x.p)
    (h : ∀ j, j < n → j ≤ t → inv (x.letter (s+j)) = x.letter (s+(t-j))) :
    2*n < x.p := by
  by_cases hs : 2*n < x.p
  · exact hs
  let j := t / 2
  have hj : j < n := by unfold j; omega
  have hj' : j ≤ t := by unfold j; omega
  have eq := h j hj hj'
  by_cases he : t-j = j
  · rw [he] at eq
    exact (hnofix _ eq).elim
  · have he' : s+(t-j) = s+j+1 := by unfold j at *; omega
    rw [he'] at eq
    exact (hred _ eq).elim

/-- A literal reading on a finite word, including the absolute phase. -/
structure Reads (w : List α) (x : Line α) (s e : Nat) : Prop where
  order : s ≤ e
  bound : e ≤ w.length
  at_pos : ∀ i, s ≤ i → i < e → w[i]? = some (x.letter i)

/-- Every current stream, in every phase, is forbidden on the side
for ten of its own periods. The side occupies [s,e) in the word. -/
def Side (S : Family α) (w : List α) (s e : Nat) : Prop :=
  ∀ x, S.current x → ∀ a t, s ≤ a → a+10*x.p ≤ e →
    ¬ (∀ j, j < 10*x.p → w[a+j]? = some (x.letter (t+j)))

variable {w v : List α} {s e a b : Nat}

theorem Reads.restrict (h : Reads w x s e) (left : s ≤ a)
    (ord : a ≤ b) (right : b ≤ e) : Reads w x a b :=
  ⟨ord, by have := h.bound; omega, fun _ hi hj => h.at_pos _ (by omega) (by omega)⟩

theorem Reads.common (h : Reads w x s e) (h' : Reads w y a b)
    {l r : Nat} (hs : s ≤ l) (ha : a ≤ l) (he : r ≤ e) (hb : r ≤ b) :
    Match x y l (r-l) := by
  intro i hi hj
  exact Option.some.inj ((h.at_pos i (by omega) (by omega)).symm.trans
    (h'.at_pos i (by omega) (by omega)))

theorem Side.bound (h : Side S w s e) (hx : S.current x) (h' : Reads w x a b)
    (hs : s ≤ a) (he : b ≤ e) : b < a+10*x.p := by
  apply Nat.lt_of_not_ge
  intro hle
  apply h x hx a a hs (by omega)
  exact fun j hj => h'.at_pos _ (by omega) (by omega)

theorem Side.special (h : Side S w s e) (hx : S.current x) (h' : Reads w y a b)
    {t} (hmatch : Match x y t (10*x.p)) (hs : s ≤ a) (he : b ≤ e) :
    b+1 < a+y.p+10*x.p := by
  apply Nat.lt_of_not_ge
  intro hle
  obtain ⟨r,hr,hr',hcopy⟩ := recur_block hmatch a
  apply h x hx r t (by omega) (by omega)
  intro j hj
  rw [hcopy j hj]
  exact h'.at_pos _ (by omega) (by omega)

/-- No extension on the given line. This is intentionally weaker than
maximality among all periods for lengths between 10p and 11p. -/
structure Run (w : List α) (x : Line α) (s e : Nat) : Prop extends Reads w x s e where
  left : ∀ i, i+1 = s → w[i]? ≠ some (x.letter i)
  right : w[e]? ≠ some (x.letter e)

def SamePrefix (w v : List α) (l : Nat) : Prop :=
  ∀ i, i < l → w[i]? = v[i]?

theorem Reads.copy (h : Reads w x s e) {l} (hp : SamePrefix w v l) (hb : e ≤ l)
    (hv : l ≤ v.length) : Reads v x s e :=
  ⟨h.order, by omega, fun i hi hj => (hp i (by omega)).symm.trans (h.at_pos i hi hj)⟩

theorem Run.copy (h : Run w x s e) {l} (hp : SamePrefix w v l) (hb : e < l)
    (hv : l ≤ v.length) : Run v x s e := by
  have := h.order
  refine ⟨h.toReads.copy hp (by omega) hv, ?_, ?_⟩
  · intro i hi
    rw [← hp i (by omega)]
    exact h.left _ hi
  · rw [← hp e hb]
    exact h.right

/-- Extend a nonempty left-blocked reading by actually testing letters. -/
theorem extend_right {e : Nat} (h : Reads w x s e)
    (hl : ∀ i, i+1 = s → w[i]? ≠ some (x.letter i)) :
    ∃ r, e ≤ r ∧ Run w x s r := by
  by_cases hr : w[e]? = some (x.letter e)
  · have he : e < w.length := by
      by_cases hlt : e < w.length
      · exact hlt
      rw [List.getElem?_eq_none (by omega)] at hr
      contradiction
    have hs := h.order
    have h' : Reads w x s (e+1) := by
      refine ⟨by omega, by omega, ?_⟩
      intro i hi hj
      by_cases hlast : i = e
      · subst i; exact hr
      exact h.at_pos _ hi (by omega)
    obtain ⟨r,hr',hnew⟩ := extend_right h' hl
    exact ⟨r, by omega, hnew⟩
  · exact ⟨e, Nat.le_refl _, h, hl, hr⟩
termination_by w.length-e
decreasing_by omega

theorem Run.distinct (h : Run w x s e) (h' : Run w y a b)
    (_hs : s < a) (he : e < b) (ha : a ≤ e) : x ≠ y := by
  intro eq
  subst y
  exact h.right (h'.at_pos e ha he)

theorem Run.ordered_overlap (h : Run w x s e) (h' : Run w y a b)
    (hx : S.current x) (hy : S.current y) (hs : s < a) (he : e < b) :
    e < a+11*x.p ∧ e < a+11*y.p ∧ e < a+x.p+y.p ∧ (x.p = y.p → e < a+x.p) := by
  have hp := x.pos
  have hq := y.pos
  by_cases ha : a ≤ e
  · have hn := h.distinct h' hs he ha
    have hm : Match x y a (e-a) := h.common h'.toReads (by omega) (by omega) (by omega) (by omega)
    obtain ⟨h1,h2,h3⟩ := overlap hx hy hn hm
    have h4 := (overlap hy hx (Ne.symm hn) hm.symm).1
    omega
  · omega

/-- A type-2 change as seen from the left. [l,a) is the old D₁ side,
[l,c) is the new D₃ side, [c,d) is the new residual. The bound on its
leftward extension is exactly the input of the extension lemma (B4).
Root lengths of the old and new central readings are equal. -/
structure LeftChange (S : Family α) (w v : List α) (y z : Line α)
    (a b l c d : Nat) : Prop where
  old : Run w y a b
  newRead : Reads v z c d
  oldCurrent : S.current y
  newCurrent : S.current z
  lengthEq : y.p = z.p
  oldCut : l ≤ a
  newCut : l ≤ c
  same : SamePrefix w v l
  oldSide : Side S w l a
  newSide : Side S v l c
  residual : c+11*z.p ≤ d
  limited : ∀ t, t+10*z.p ≤ c → ¬ Reads v z t d

variable {l c d : Nat}

theorem LeftChange.old_cost_aux {r : Nat} (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x) (hs : s < a) (he : e < b)
    (hlen : s+r*x.p+21*x.p ≤ e) : s+r*x.p < l ∧ e < l+21*x.p := by
  have hp := x.pos
  have h1 := (g.ordered_overlap h.old hx h.oldCurrent hs he).1
  have hl := h.oldCut
  by_cases hempty : e ≤ l
  · omega
  have side := h.oldSide.bound hx
    (g.restrict (a := max s l) (b := min e a) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  omega

theorem LeftChange.old_cost (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x) (hs : s < a) (he : e < b)
    (hlen : s+32*x.p ≤ e) : s+11*x.p < l ∧ e < l+21*x.p := by
  exact h.old_cost_aux (r:=11) g hx hs he (by omega)

theorem LeftChange.new_cost (h : LeftChange S w v y z a b l c d)
    (g : Run v x s e) (hx : S.current x)
    (hl : s+10*x.p < l) (he : l ≤ e) : e < d ∧ e < l+21*x.p := by
  have hp := x.pos
  have hq := z.pos
  have hc := h.newCut
  have hd := h.residual
  have side := h.newSide.bound hx
    (g.restrict (a := l) (b := min e c) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  by_cases hstop : e ≤ c
  · omega
  by_cases hn : x = z
  · subst z
    by_cases hreach : d ≤ e
    · exact (h.limited s (by omega)
        (g.restrict (by omega) (by omega) hreach)).elim
    exact (g.right (h.newRead.at_pos e (by omega) (by omega))).elim
  have hm : Match x z c (min e d - c) :=
    g.common h.newRead (by omega) (by omega) (by omega) (by omega)
  have h1 := (overlap hx h.newCurrent hn hm).1
  have h2 := (overlap h.newCurrent hx (Ne.symm hn) hm.symm).1
  omega

/-- For a single neighbour, retaining more than ten periods suffices.
The stronger eleven-period conclusion is available with r = 11. -/
theorem one_end_aux {r : Nat} (hr : 10 ≤ r) (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x) (hs : s < a) (he : e < b)
    (hlen : s+r*x.p+21*x.p ≤ e) :
    ∃ e', Run v x s e' ∧ e' < d ∧
      s+r*x.p < min e l ∧ min e l ≤ e' ∧
      e < min e l + 21*x.p ∧ e' < min e l + 21*x.p ∧
      (e < l → e' = e) := by
  have bound := Nat.mul_le_mul_right x.p hr
  have hp := x.pos
  have hc := h.newCut
  have hd := h.newRead.bound
  have hcd := h.newRead.order
  obtain ⟨hpart,hcost⟩ := h.old_cost_aux (r:=r) g hx hs he hlen
  by_cases early : e < l
  · exact ⟨e, g.copy h.same early (by omega), by omega, by omega, by omega,
      by omega, by omega, fun _ => rfl⟩
  have keep := (g.restrict (a := s) (b := l) (by omega) (by omega)
    (by omega)).copy h.same (by omega) (by omega)
  have hleft : ∀ i, i+1 = s → v[i]? ≠ some (x.letter i) := by
    intro i hi
    rw [← h.same i (by omega)]
    exact g.left _ hi
  obtain ⟨r,hr,g'⟩ := extend_right keep hleft
  obtain ⟨hstop,hnew⟩ := h.new_cost g' hx (by omega) hr
  exact ⟨r, g', hstop, by omega, by omega, by omega, by omega, by omega⟩

theorem one_end_paid (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x) (hs : s < a) (he : e < b)
    (hlen : s+31*x.p ≤ e ∨ s+20*x.p+(e-a) ≤ e) :
    ∃ e', Run v x s e' ∧ e' < d ∧
      s+10*x.p < min e l ∧ min e l ≤ e' ∧
      e < min e l + 21*x.p ∧ e' < min e l + 21*x.p ∧
      (e < l → e' = e) := by
  have hp := x.pos
  have hc := h.newCut
  have hd := h.newRead.bound
  have hcd := h.newRead.order
  have paid : s+10*x.p < min e l ∧ e < min e l + 21*x.p := by
    rcases hlen with z|z
    · have := h.old_cost_aux (r:=10) g hx hs he (by omega)
      omega
    by_cases early : e < l
    · omega
    have := h.oldCut
    have := (g.ordered_overlap h.old hx h.oldCurrent hs he).1
    have side := h.oldSide.bound hx
      (g.restrict (a:=max s l) (b:=min e a) (by omega) (by omega) (by omega))
      (by omega) (by omega)
    omega
  obtain ⟨hpart,hcost⟩ := paid
  by_cases early : e < l
  · exact ⟨e, g.copy h.same early (by omega), by omega, by omega, by omega,
      by omega, by omega, fun _ => rfl⟩
  have keep := (g.restrict (a := s) (b := l) (by omega) (by omega)
    (by omega)).copy h.same (by omega) (by omega)
  have hleft : ∀ i, i+1 = s → v[i]? ≠ some (x.letter i) := by
    intro i hi
    rw [← h.same i (by omega)]
    exact g.left _ hi
  obtain ⟨r,hr,g'⟩ := extend_right keep hleft
  obtain ⟨hstop,hnew⟩ := h.new_cost g' hx (by omega) hr
  exact ⟨r, g', hstop, by omega, by omega, by omega, by omega, by omega⟩

/-- The one-sided repair lemma. Both deletion and addition are <21p,
the unchanged part is >11p, the right endpoint stops before d, and
the original blocker remains when it was inside the retained prefix. -/
theorem one_end (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x) (hs : s < a) (he : e < b)
    (hlen : s+32*x.p ≤ e) :
    ∃ e', Run v x s e' ∧ e' < d ∧
      s+11*x.p < min e l ∧ min e l ≤ e' ∧
      e < min e l + 21*x.p ∧ e' < min e l + 21*x.p ∧
      (e < l → e' = e) :=
  one_end_aux (r:=11) (by decide) h g hx hs he (by omega)

/-- Every earlier ordered run retains its right blocker, regardless of
the period of that earlier run. -/
theorem shield {u : Line α} {i j}
    (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x) (hs : s < a) (he : e < b)
    (hlen : s+32*x.p ≤ e) (f : Run w u i j) (hu : S.current u)
    (hi : i < s) (hj : j < e) : j < l ∧ Run v u i j := by
  have hc := h.newCut
  have hd := h.newRead.bound
  have hcd := h.newRead.order
  have hpart := (h.old_cost g hx hs he hlen).1
  have hf := (f.ordered_overlap g hu hx hi hj).2.1
  exact ⟨by omega, f.copy h.same (by omega) (by omega)⟩

/-- Data needed from a neighbouring turned occurrence on the left
of a short image. The inequality b < s + 10p is the direction-of-loss
condition, not a general consequence of the 11p overlap estimate.
If b > s, the condition on the intervening side is vacuous. -/
def LeftGuard (S : Family α) (w : List α) (x : Line α) (s : Nat) : Prop :=
  ∃ (z : Line α) (a b : Nat), S.current z ∧ Run w z a b ∧
    a+88*x.p ≤ b ∧ b < s+10*x.p ∧ Side S w b s

def RightGuard (S : Family α) (w : List α) (x : Line α) (e : Nat) : Prop :=
  ∃ (z : Line α) (a b : Nat), S.current z ∧ Run w z a b ∧
    a+88*x.p ≤ b ∧ e < a+10*x.p ∧ Side S w e a

theorem guard_left (hx : S.current x) (hy : S.current y) (hne : x ≠ y)
    {i j : Nat} (h : Match x y s (10*x.p)) (g : Reads w y i j)
    (hi : i ≤ s) (hj : s+10*x.p ≤ j) (lg : LeftGuard S w x s) :
    s+4 ≤ i+2*(y.p+10*x.p) := by
  obtain ⟨z,a,b,hz,hf,hlen,hb,hside⟩ := lg
  have hp := x.pos
  have hq := (special_period hx hy hne h).2.1
  have hgap : s + 2 ≤ max i b + (y.p+10*x.p) := by
    by_cases gap : b ≤ s
    · have := hside.special hx (g.restrict (a := max i b) (b := s)
        (by omega) (by omega) (by omega)) h (by omega) (by omega)
      omega
    · omega
  have hpart : min s b + 2 ≤ i + (y.p+10*x.p) := by
    by_cases hit : i ≤ b
    · have hn : y ≠ z := by
        intro eq
        subst z
        exact hf.right (g.at_pos _ hit (by omega))
      have hm : Match y z (max i a) (b - max i a) :=
        g.common hf.toReads (by omega) (by omega) (by omega) (by omega)
      have hbound := special_overlap hx hz hn h hm
      omega
    · omega
  omega

theorem guard_right (hx : S.current x) (hy : S.current y) (hne : x ≠ y)
    {i j : Nat} (h : Match x y s (10*x.p)) (g : Reads w y i j)
    (hi : i+10*x.p ≤ e) (hj : e ≤ j) (rg : RightGuard S w x e) :
    j+4 ≤ e+2*(y.p+10*x.p) := by
  obtain ⟨z,a,b,hz,hf,hlen,ha,hside⟩ := rg
  have hp := x.pos
  have hq := (special_period hx hy hne h).2.1
  have hgap : min a j + 2 ≤ e+(y.p+10*x.p) := by
    by_cases gap : e ≤ a
    · have := hside.special hx (g.restrict (a := e) (b := min a j)
        (by omega) (by omega) (by omega)) h (by omega) (by omega)
      omega
    · omega
  have hpart : j+2 ≤ max a e + (y.p+10*x.p) := by
    by_cases hit : a ≤ j
    · have hn : y ≠ z := by
        intro eq
        subst z
        exact hf.left (a-1) (by omega) (g.at_pos _ (by omega) (by omega))
      have hm : Match y z a (min j b - a) :=
        g.common hf.toReads (by omega) (by omega) (by omega) (by omega)
      have hbound := special_overlap hx hz hn h hm
      omega
    · omega
  omega

theorem Run.no_proper_cover (f : Run w x s e) (hpos : s < e)
    (g : Reads w x a b) (ha : a ≤ s) (hb : e ≤ b) : a = s ∧ b = e := by
  constructor
  · by_cases eq : a = s
    · exact eq
    exact (f.left (s-1) (by omega) (g.at_pos _ (by omega) (by omega))).elim
  · by_cases eq : b = e
    · exact eq
    exact (f.right (g.at_pos _ (by omega) (by omega))).elim

/-- Border order lemma for 251: a run longer than or equal to 10p,
guarded on both sides in the short case, cannot be contained in any
distinct current reading of measure at least 10. -/
theorem no_cover (hx : S.current x) (hy : S.current y)
    (f : Run w x s e) (g : Reads w y a b) (hf : s+10*x.p ≤ e)
    (hg : a+10*y.p ≤ b) (ha : a ≤ s) (hb : e ≤ b)
    (guards : e < s+11*x.p → LeftGuard S w x s ∧ RightGuard S w x e) :
    x = y ∧ a = s ∧ b = e := by
  have hp := x.pos
  by_cases heq : x = y
  · subst y
    exact ⟨rfl, f.no_proper_cover (by omega) g ha hb⟩
  have hm : Match x y s (e-s) := f.common g (by omega) ha (by omega) hb
  have hshort := (overlap hx hy heq hm).1
  have hten : Match x y s (10*x.p) := hm.inside (by omega) (by omega)
  have hq := (special_period hx hy heq hten).1
  obtain ⟨hl,hr⟩ := guards (by omega)
  have hleft := guard_left hx hy heq hten g ha (by omega) hl
  have hright := guard_right hx hy heq hten g (by omega) hb hr
  omega

/-- A nonempty overlap fixes both endpoints when a maximal extension
on the same phased line is taken. -/
theorem Run.contains (f : Run w x s e) (g : Reads w x a b)
    (ha : a < e) (hb : s < b) : s ≤ a ∧ b ≤ e := by
  constructor
  · by_cases h : s ≤ a
    · exact h
    exact (f.left (s-1) (by omega) (g.at_pos _ (by omega) (by omega))).elim
  · by_cases h : b ≤ e
    · exact h
    exact (f.right (g.at_pos _ (by omega) (by omega))).elim

theorem Run.coincide (f : Run w x s e) (g : Run w x a b)
    (ha : a < e) (hb : s < b) : a = s ∧ b = e := by
  have := f.contains g.toReads ha hb
  have := g.contains f.toReads hb ha
  omega

variable {G : Type}

/-- Vertices are values of actual prefixes. The instance for the canonical
map of a rank is proved in First/Vertices.lean using IH 8 and IH 9. -/
def Simple (eval : List α → G) (w : List α) : Prop :=
  ∀ i j, i ≤ w.length → j ≤ w.length → eval (w.take i) = eval (w.take j) → i = j

/-- A placed reading in positive orientation on the axis (γ,lab):
the coordinate at position a is t. Vertices include the terminal cut. -/
structure Placed (eval : List α → G) (w : List α) (γ : Int → G) (lab : Int → α)
    (a b : Nat) (t : Int) : Prop where
  ord : a ≤ b
  bound : b ≤ w.length
  vertex : ∀ i, a ≤ i → i ≤ b → eval (w.take i) = γ (t + (i : Int) - a)
  letter : ∀ i, a ≤ i → i < b → w[i]? = some (lab (t + (i : Int) - a))

/-- If the coordinate intervals meet at even one vertex (possibly an end),
the placement of the second reading in the word is forced. The two copies
need not have any letter in common a priori. -/
theorem position {eval : List α → G} {γ : Int → G} {lab : Int → α} {t : Int}
    (hw : Simple eval w) (h : Placed eval w γ lab s e 0)
    (h' : Placed eval w γ lab a b t) (ha : t ≤ (e : Int)-s) (hb : 0 ≤ t+(b : Int)-a) :
    (a : Int) = (s : Int) + t := by
  have he := h.ord
  have he' := h.bound
  have hab := h'.ord
  have hab' := h'.bound
  let i := ((s : Int) + max 0 t).toNat
  let j := ((a : Int) + max 0 t - t).toNat
  have hi : (i : Int) = s + max 0 t := by unfold i; omega
  have hj : (j : Int) = a + max 0 t - t := by unfold j; omega
  have hij : i = j := by
    apply hw i j (by omega) (by omega)
    rw [h.vertex i (by omega) (by omega), h'.vertex j (by omega) (by omega)]
    congr 1
    omega
  omega

/-- Positional part of the reverse-turn lemma, conditional only on the
axis and vertex data for the two readings in the returned word. The
displacement inequality is q' ≤ n-20 in letter units. -/
theorem reverse_place {eval : List α → G} {γ : Int → G} {lab : Int → α}
    {dl dr u v : Int} (hw : Simple eval w) (f : Run w x s e)
    (axis : ∀ i : Nat, x.letter i = lab ((i : Int)-s))
    (old : Placed eval w γ lab s e 0) (back : Placed eval w γ lab a b (dl+u))
    (finish : dl+u+(b : Int)-a = (e : Int)-s-dr-v)
    (hdl : -10*(x.p : Int) < dl) (hdr : -10*(x.p : Int) < dr)
    (hc : dl+dr ≤ (e : Int)-s-20*x.p)
    (hu : u < 10*(x.p : Int)) (hv : v < 10*(x.p : Int)) :
    (a : Int) = (s : Int)+dl+u ∧ s ≤ a ∧ a < b ∧ b ≤ e ∧ Reads w x a b ∧
    ∀ i j, Run w x i j → i ≤ a → b ≤ j → i = s ∧ j = e := by
  have hp := x.pos
  have hab : a < b := by omega
  have pos := position hw old back (by omega) (by omega)
  have read : Reads w x a b := by
    refine ⟨by omega, back.bound, ?_⟩
    intro i hi hj
    rw [back.letter i hi hj, axis]
    have hcoord : dl+u+(i : Int)-a = (i : Int)-s := by omega
    rw [hcoord]
  obtain ⟨h1,h2⟩ := f.contains read (by omega) (by omega)
  refine ⟨by omega,h1,hab,h2,read,?_⟩
  intro i j g hi hj
  exact f.coincide g (by omega) (by omega)

end Burnside253.Geometry
end

-- Burnside253/Windows
section
/-!
# Cuts of a periodic window

The cuts are absolute positions. A cell is a half-open interval. Cutting at
its boundary does not split it. In particular, two cuts through one cell
must only use one unit in the count of split cells. No group-theoretic
hypotheses enter this geometric part of the proof.
-/
namespace Burnside253.Windows

/-- The first `size` translates of a nonempty mark of width at most one turn. -/
structure Grid where
  first : Nat
  step : Nat
  width : Nat
  size : Nat
  pos : 0 < width
  fits : width ≤ step

namespace Grid
variable (G : Grid)

def lo (i : Nat) : Nat := G.first + i * G.step
def hi (i : Nat) : Nat := G.lo i + G.width

/-- Number of cells whose left endpoint lies strictly before the cut. -/
def starts (a : Nat) : Nat := min G.size ((a + G.step - 1 - G.first) / G.step)
/-- Number of cells whose right endpoint lies at or before the cut. -/
def ends (b : Nat) : Nat := min G.size ((b + G.step - G.width - G.first) / G.step)

theorem starts_spec {i a : Nat} : i < G.starts a ↔ i < G.size ∧ G.lo i < a := by
  have p := G.pos
  have f := G.fits
  rw [starts, Nat.lt_min, Nat.lt_iff_add_one_le, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (show 0 < G.step by omega),
    Nat.add_mul, Nat.one_mul, lo]
  omega

theorem ends_spec {i b : Nat} : i < G.ends b ↔ i < G.size ∧ G.hi i ≤ b := by
  have p := G.pos
  have f := G.fits
  rw [ends, Nat.lt_min, Nat.lt_iff_add_one_le, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (show 0 < G.step by omega),
    Nat.add_mul, Nat.one_mul, hi, lo]
  omega

theorem ends_le_starts (a : Nat) : G.ends a ≤ G.starts a := by
  apply Nat.le_of_not_gt
  intro z
  obtain ⟨hi,hb⟩ := G.ends_spec.mp z
  have := G.starts_spec.mpr ⟨hi,show G.lo (G.starts a) < a by
    unfold Grid.hi at hb
    have := G.pos
    omega⟩
  omega

theorem starts_le_ends_add_one (a : Nat) : G.starts a ≤ G.ends a + 1 := by
  apply Nat.le_of_not_gt
  intro z
  obtain ⟨hi,ha⟩ := G.starts_spec.mp z
  rw [lo, Nat.add_mul, Nat.one_mul] at ha
  have := G.ends_spec.mpr
    ⟨show G.ends a < G.size by omega,show G.hi (G.ends a) ≤ a by
      rw [Grid.hi, lo]
      have := G.fits
      omega⟩
  omega

/-- Cell indices in [a,b) form one consecutive segment, even when b<a. -/
theorem contains_iff {a b i : Nat} :
    (i < G.size ∧ a ≤ G.lo i ∧ G.hi i ≤ b) ↔
    G.starts a ≤ i ∧ i < G.ends b := by
  have H := G.starts_spec (a:=a) (i:=i)
  have K := G.ends_spec (b:=b) (i:=i)
  omega

def whole (a b : Nat) : Nat := G.ends b - G.starts a

@[simp] theorem empty (a : Nat) : G.whole a a = 0 :=
  Nat.sub_eq_zero_of_le (G.ends_le_starts a)

theorem one_cut (a b c : Nat) :
    G.whole a c ≤ G.whole a b + G.whole b c + 1 := by
  unfold whole
  have := G.starts_le_ends_add_one b
  omega

theorem starts_mono {a b : Nat} (h : a ≤ b) : G.starts a ≤ G.starts b := by
  apply Nat.le_of_not_gt
  intro z
  obtain ⟨hi,ha⟩ := G.starts_spec.mp z
  exact Nat.lt_irrefl _ (G.starts_spec.mpr ⟨hi, Nat.lt_of_lt_of_le ha h⟩)

theorem ends_mono {a b : Nat} (h : a ≤ b) : G.ends a ≤ G.ends b := by
  apply Nat.le_of_not_gt
  intro z
  obtain ⟨hi,ha⟩ := G.ends_spec.mp z
  exact Nat.lt_irrefl _ (G.ends_spec.mpr ⟨hi, Nat.le_trans ha h⟩)


/-- A cell wholly in [a,c) split strictly by b. -/
def Split (a b c : Nat) : Prop :=
  ∃ i, i < G.size ∧ a ≤ G.lo i ∧ G.lo i < b ∧ b < G.hi i ∧ G.hi i ≤ c

theorem split_iff {a b c : Nat} :
    G.Split a b c ↔
    G.starts a ≤ G.ends b ∧ G.ends b < G.starts b ∧ G.starts b ≤ G.ends c := by
  have h := G.starts_le_ends_add_one b
  constructor
  · rintro ⟨i,hi,ha,hb,hb',hc⟩
    have h₁ := G.contains_iff.mp ⟨hi,ha,hc⟩
    have h₂ := G.starts_spec.mpr ⟨hi,hb⟩
    have h₃ := G.ends_spec (b:=b) (i:=i)
    omega
  · rintro ⟨ha,hb,hc⟩
    obtain ⟨hi,hl,hr⟩ := (G.contains_iff (i:=G.ends b) (a:=a) (b:=c)).mpr ⟨ha,by omega⟩
    have h₁ := (G.starts_spec.mp hb).2
    have h₂ := G.ends_spec (b:=b) (i:=G.ends b)
    exact ⟨_,hi,hl,h₁,by omega,hr⟩

theorem cut_eq {a b c : Nat} (ha : a ≤ b) (hc : b ≤ c) :
    G.whole a c = G.whole a b + G.whole b c + 1 ↔ G.Split a b c := by
  rw [split_iff]
  have h₁ := G.starts_le_ends_add_one b
  have h₂ := G.ends_le_starts b
  have h₃ := G.starts_mono ha
  have h₄ := G.ends_mono hc
  unfold whole
  omega

theorem cut_le {a b c : Nat} (ha : a ≤ b) (hc : b ≤ c) :
    G.whole a b + G.whole b c ≤ G.whole a c := by
  have h₂ := G.ends_le_starts b
  have h₃ := G.starts_mono ha
  have h₄ := G.ends_mono hc
  unfold whole
  omega

/-- Empty pieces and repeated cuts are allowed. -/
def Ordered (a : Nat) (cuts : List Nat) (c : Nat) : Prop :=
  match cuts with
  | [] => a ≤ c
  | b :: bs => a ≤ b ∧ Ordered b bs c

theorem Ordered.bounds {a c : Nat} {cuts : List Nat} (o : Ordered a cuts c) : a ≤ c := by
  induction cuts generalizing a with
  | nil => exact o
  | cons b bs ih =>
    rw [Ordered] at o
    exact Nat.le_trans o.1 (ih o.2)

/-- Number of cells untouched by all the cuts. -/
def intact (a : Nat) (cuts : List Nat) (c : Nat) : Nat :=
  match cuts with
  | [] => G.whole a c
  | b :: bs => G.whole a b + intact b bs c

/-- Read cuts from left to right. An already split mark starts before
the new left endpoint, so it cannot be counted a second time. -/
def broken (a : Nat) (cuts : List Nat) (c : Nat) : Nat :=
  match cuts with
  | [] => 0
  | b :: bs => (G.whole a c - (G.whole a b + G.whole b c)) + broken b bs c

/-- Equality case. Each cut splits a cell entirely to the right of the
previous cut. This explicitly rules out two cuts in the same cell. -/
def Fresh (a : Nat) (cuts : List Nat) (c : Nat) : Prop :=
  match cuts with
  | [] => True
  | b :: bs => G.Split a b c ∧ Fresh b bs c

theorem count {a c : Nat} {cuts : List Nat} (o : Ordered a cuts c) :
    G.whole a c = G.intact a cuts c + G.broken a cuts c ∧
    G.broken a cuts c ≤ cuts.length ∧
    (G.broken a cuts c = cuts.length ↔ G.Fresh a cuts c) := by
  induction cuts generalizing a with
  | nil => simp [intact, broken, Fresh]
  | cons b bs ih =>
    rw [Ordered] at o
    obtain ⟨sum,bd,eq⟩ := ih o.2
    have lower := G.cut_le o.1 o.2.bounds
    have upper := G.one_cut a b c
    rw [intact, broken, Fresh, List.length_cons, ← G.cut_eq o.1 o.2.bounds, ← eq]
    omega

/-- The first nine shifts of a whole turn are visible in a tenfold
window, even when the first start is at the end of its first turn. -/
theorem nine {q : Nat} (hq : q ≤ G.first) (hh : G.first ≤ q + G.step)
    (hs : 9 ≤ G.size) : 9 ≤ G.whole q (q + 10 * G.step) := by
  have h₀ := G.starts_spec (a:=q) (i:=0)
  have h₈ := G.ends_spec (b:=q + 10*G.step) (i:=8)
  simp only [hi, lo, Nat.zero_mul, Nat.add_zero] at h₀ h₈
  have := G.fits
  unfold whole
  omega

/-- At least four entire consecutive marks survive in the copy. Under
rigidity the flanks contain no whole cell and this increases to five. -/
theorem copy {a b c d e f δ τ : Nat}
    (h : 9 + δ ≤ G.whole a f)
    (flanks : G.whole a b + G.whole e f ≤ τ + δ)
    (side₁ : G.whole b c = 0) (side₂ : G.whole d e = 0) :
    5 ≤ G.whole c d + τ := by
  have t₁ := G.one_cut a b f
  have t₂ := G.one_cut b c f
  have t₃ := G.one_cut c d f
  have t₄ := G.one_cut d e f
  omega

/-- The 10-free or periodic pieces of a rigid middle contain no
cell. Each of its two optional cuts can split at most one. -/
theorem middle {a b c d gL gR : Nat}
    (z₁ : G.whole a b = 0) (z₂ : G.whole b c = 0) (z₃ : G.whole c d = 0)
    (left : a ≠ b → 1 ≤ gL) (right : c ≠ d → 1 ≤ gR) :
    G.whole a d ≤ gL + gR := by
  have h₁ := G.one_cut a b d
  have h₂ := G.one_cut b c d
  by_cases l : a = b
  · subst b
    by_cases r : c = d
    · subst d; omega
    · have := right r; omega
  · have := left l
    by_cases r : c = d
    · subst d; omega
    · have := right r; omega

/-- Upper bound on whole marks between a flank, an outgoing side, and
a left arm. When the arm is empty and not clipped, a cut is redundant. -/
theorem left_zone {a b c d eL : Nat}
    (flank : G.whole a b = 0) (side : G.whole b c = 0)
    (clipped : 0 < eL → a = c) (e : eL ≤ 1) :
    G.whole a d + 2*eL ≤ G.whole c d + 2 ∧
    (c = d → G.whole a d ≤ 1) := by
  have h := G.one_cut a b c
  have k := G.one_cut a c d
  constructor
  · by_cases z : 0 < eL
    · rw [clipped z]; omega
    · omega
  · intro hcd; subst d; omega

theorem right_zone {d e f g eR : Nat}
    (side : G.whole e f = 0) (flank : G.whole f g = 0)
    (clipped : 0 < eR → e = g) (er : eR ≤ 1) :
    G.whole d g + 2*eR ≤ G.whole d e + 2 ∧
    (d = e → G.whole d g ≤ 1) := by
  have h := G.one_cut e f g
  have k := G.one_cut d e g
  constructor
  · by_cases z : 0 < eR
    · rw [clipped z]; omega
    · omega
  · intro hde; subst d; omega

/-- Final rigid-cell count. The two arm estimates are the hypotheses
of the capacity lemma. The conclusion is independent of the exponent
and, in particular, also applies with the 52-period marking threshold.

The single nonempty arm case uses the count in the entire middle:
with two unused cuts it is impossible to reach nine cells. -/
theorem hard {a b c d e f g h i j eL eR gL gR : Nat}
    (ab : G.whole a b = 0) (bc : G.whole b c = 0)
    (de : G.whole d e = 0) (ef : G.whole e f = 0) (fg : G.whole f g = 0)
    (hi' : G.whole h i = 0) (ij : G.whole i j = 0)
    (e₁ : eL ≤ 1) (e₂ : eR ≤ 1) (g₁ : gL ≤ 1) (g₂ : gR ≤ 1)
    (cl : 0 < eL → a = c) (cr : 0 < eR → h = j)
    (gl : d ≠ e → 1 ≤ gL) (gr : f ≠ g → 1 ≤ gR)
    (l : G.whole c d ≤ 1 + 2*eL) (r : G.whole g h ≤ 1 + 2*eR)
    (ll : 0 < G.whole c d → g ≠ h → 0 < G.whole d g + G.whole g h →
      0 < gL → G.whole c d ≤ 2*eL)
    (rr : 0 < G.whole g h → c ≠ d → 0 < G.whole d g + G.whole c d →
      0 < gR → G.whole g h ≤ 2*eR) :
    G.whole a j ≤ 8 := by
  have m := G.middle de ef fg gl gr
  obtain ⟨hl,hl'⟩ := G.left_zone (d:=d) ab bc cl e₁
  obtain ⟨hr,hr'⟩ := G.right_zone (d:=g) hi' ij cr e₂
  have z := G.one_cut a d j
  have y := G.one_cut d g j
  have lzero : c = d → G.whole c d = 0 := by intro H; rw [H, empty]
  have rzero : g = h → G.whole g h = 0 := by intro H; rw [H, empty]
  clear ab bc de ef fg hi' ij cl cr gl gr
  by_cases L : c = d
  · have := hl' L; omega
  by_cases R : g = h
  · have := hr' R; omega
  have sl : G.whole c d + gL ≤ 1 + 2*eL ∨ G.whole d g + G.whole g h = 0 := by
    by_cases H : 0 < G.whole c d ∧ 0 < G.whole d g + G.whole g h ∧ 0 < gL
    · have := ll H.1 R H.2.1 H.2.2; omega
    · omega
  have sr : G.whole g h + gR ≤ 1 + 2*eR ∨ G.whole d g + G.whole c d = 0 := by
    by_cases H : 0 < G.whole g h ∧ 0 < G.whole d g + G.whole c d ∧ 0 < gR
    · have := rr H.1 L H.2.1 H.2.2; omega
    · omega
  omega

/-- Equation (5) of the window section, at actual cuts. In the equality
case there are exactly B cuts, each splitting a different whole mark. -/
theorem tight {a b δ Ω t jh f k s j e : Nat} {cuts : List Nat}
    (order : Ordered a cuts b) (total : G.whole a b = 9 + δ)
    (assign : G.intact a cuts b = Ω + t + jh)
    (terminal : t ≤ min 1 (f+e) + δ) (frac : jh ≤ j)
    (parts : cuts.length + e ≤ f+1+k+s+j) :
    9+δ = Ω + t + jh + G.broken a cuts b ∧
    G.broken a cuts b + e ≤ f+1+k+s+j ∧
    8+e ≤ Ω+f+k+s+2*j+min 1 (f+e) ∧
    (8+e = Ω+f+k+s+2*j+min 1 (f+e) →
      G.Fresh a cuts b ∧ cuts.length + e = f+1+k+s+j ∧ jh = j ∧ t = min 1 (f+e) + δ) := by
  obtain ⟨sum,upper,eq⟩ := G.count order
  rw [← eq]
  omega

/-- The one-side case with at most one reader forces equality throughout. -/
theorem joint {a b δ Ω t jh f s e : Nat} {cuts : List Nat}
    (order : Ordered a cuts b) (total : G.whole a b = 9 + δ)
    (assign : G.intact a cuts b = Ω + t + jh)
    (terminal : t ≤ min 1 (f+e) + δ) (frac : jh ≤ 0)
    (parts : cuts.length + e ≤ f+1+2+s+0)
    (flanks : f+e ≤ 2) (sides : s ≤ 1) (capacity : Ω ≤ 2+2*e) :
    f+e = 2 ∧ s = 1 ∧ Ω = 2 + 2*e ∧ G.Fresh a cuts b ∧
      cuts.length + e = f+1+2+s ∧ t = 1+δ := by
  obtain ⟨_,_,lower,sharp⟩ := G.tight order total assign terminal frac parts
  obtain ⟨fresh,eq,_,teq⟩ := sharp (by omega)
  exact ⟨by omega,by omega,by omega,fresh,eq,by omega⟩

end Grid

/-- A run of length B and period d translated by v, with first start a.
A free side cannot contain a 10th power in any such translate. -/
def FreeSide (a v B d l r : Nat) : Prop :=
  ∀ j x : Nat, l ≤ x → x + 10*d ≤ r → a + j*v ≤ x →
    x + 10*d ≤ a + j*v + B → False

/-- A periodic flank cannot cover the first eleven periods of a run
together with the left blocker. -/
def Flank (a v d l r : Nat) : Prop :=
  ∀ j : Nat, l < a + j*v → a + j*v + 11*d ≤ r → False

/-- Assumptions on actual long marks in an arm [l,r). Use the union of
the marks of the two words after identifying their common interval.
The blocker clauses only concern portions of the run visible in the arm. -/
structure Arm (a v B d l r : Nat) (mark : Nat → Nat → Prop) : Prop where
  inside : ∀ L R, mark L R → l < L → R < r → False
  leftBlock : ∀ L R j, mark L R →
    l < a+j*v → a+j*v+11*d ≤ r → L < a+j*v → a+j*v+11*d ≤ R → False
  rightBlock : ∀ L R j, mark L R →
    l+11*d ≤ a+j*v+B → a+j*v+B < r →
    L+11*d ≤ a+j*v+B → a+j*v+B < R → False
  /-- Two adjacent disjoint separators cannot both be clear. -/
  meet : ∀ j z, l ≤ z → z+20*d ≤ r → a+j*v ≤ z → z+20*d ≤ a+j*v+B →
    ∃ L R, mark L R ∧ L < z+20*d ∧ z < R

section Run
variable {a v B d l r : Nat} {mark : Nat → Nat → Prop}

theorem Arm.bound (h : Arm a v B d l r mark) (j : Nat)
    (hd : 0 < d) (hv : 21*d ≤ v) (hB : 21*d ≤ B) (fit : B < v+d)
    (left : l ≤ a+j*v) : r < a+(j+2)*v+11*d := by
  apply Nat.lt_of_not_ge
  intro endpt
  let z := max (a+(j+1)*v) (a+j*v+B)
  have zl : a+(j+1)*v ≤ z := Nat.le_max_left _ _
  have zb : a+j*v+B ≤ z := Nat.le_max_right _ _
  have zr : z+20*d ≤ a+(j+2)*v := by
    unfold z
    rw [Nat.add_mul j 2, Nat.add_mul j 1, Nat.one_mul]
    omega
  have zm : z+20*d ≤ a+(j+1)*v+B := by
    unfold z
    rw [Nat.add_mul j 1, Nat.one_mul]
    omega
  obtain ⟨L,R,m,hL,hR⟩ := h.meet (j+1) z (by omega) (by omega) zl zm
  apply h.inside L R m
  · apply Nat.lt_of_not_ge
    intro u
    exact h.rightBlock L R j m (by omega) (by omega) (by omega) (by omega)
  · apply Nat.lt_of_not_ge
    intro u
    exact h.leftBlock L R (j+2) m (by omega) (by omega) (by omega) (by omega)

theorem FreeSide.bound (h : FreeSide a v B d l r) (j : Nat)
    (hB : 21*d ≤ B) (left : l ≤ a+j*v+11*d) : r < a+j*v+21*d := by
  apply Nat.lt_of_not_ge
  intro endpt
  exact h j (a+j*v+11*d) left (by omega) (by omega) (by omega)

theorem Flank.bound (h : Flank a v d l r) (j : Nat)
    (left : l < a+j*v) : r < a+j*v+11*d := by
  exact Nat.lt_of_not_ge (h j left)

theorem mixed_bound (h : Flank a v d l r ∨ FreeSide a v B d l r) (j : Nat)
    (hB : 21*d ≤ B) (left : l < a+j*v) : r < a+j*v+11*d := by
  rcases h with hl|hf
  · exact hl.bound j left
  · apply Nat.lt_of_not_ge
    intro endpt
    exact hf j (a+j*v) (by omega) (by omega) (by omega) (by omega)

/-- Nine pieces of the rigid window; empty pieces are permitted.
For a prefix one can set the missing pieces to the empty interval. -/
structure NinePieces (q a v B d : Nat) where
  x₁ : Nat
  x₂ : Nat
  x₃ : Nat
  x₄ : Nat
  x₅ : Nat
  x₆ : Nat
  x₇ : Nat
  x₈ : Nat
  markL : Nat → Nat → Prop
  markR : Nat → Nat → Prop
  order : q ≤ x₁ ∧ x₁ ≤ x₂ ∧ x₂ ≤ x₃ ∧ x₃ ≤ x₄ ∧ x₄ ≤ x₅ ∧ x₅ ≤ x₆ ∧
    x₆ ≤ x₇ ∧ x₇ ≤ x₈ ∧ x₈ ≤ q+10*v
  left : Flank a v d q x₁
  outL : FreeSide a v B d x₁ x₂
  armL : Arm a v B d x₂ x₃ markL
  U : FreeSide a v B d x₃ x₄
  P : Flank a v d x₄ x₅ ∨ FreeSide a v B d x₄ x₅
  W : FreeSide a v B d x₅ x₆
  armR : Arm a v B d x₆ x₇ markR
  outR : FreeSide a v B d x₇ x₈
  right : Flank a v d x₈ (q+10*v)

variable {q : Nat}

/-- Improvement of the nine-cut computation: 21 suffices if the
length of one turn v is at least 21d. The equality v=21d is allowed,
since the cut after each free side is strictly before its test endpoint. -/
theorem rigid_run_21 (w : NinePieces q a v B d)
    (ha : q < a) (phase : a ≤ q+v) (hd : 0 < d)
    (fit : B < v+d) (hv : 21*d ≤ v) : B < 21*d := by
  apply Nat.lt_of_not_ge
  intro hB
  have h₁ := w.left.bound 0 (by omega)
  have h₂ := w.outL.bound 0 hB (by omega)
  have h₃ := w.armL.bound 1 hd hv hB fit (by omega)
  have h₄ := w.U.bound 3 hB (by omega)
  have h₅ := mixed_bound w.P 4 hB (by omega)
  have h₆ := w.W.bound 4 hB (by omega)
  have h₇ := w.armR.bound 5 hd hv hB fit (by omega)
  have h₈ := w.outR.bound 7 hB (by omega)
  have h₉ := w.right.bound 8 (by omega)
  omega

/-- The uniform 22-period bound of the 251 variant. -/
theorem rigid_run_22 (w : NinePieces q a v B d)
    (ha : q < a) (phase : a ≤ q+v) (hd : 0 < d)
    (fit : B < v+d) : B < 22*d := by
  by_cases h : 21*d ≤ v
  · have := rigid_run_21 w ha phase hd fit h; omega
  · omega

end Run
end Burnside253.Windows
end

-- Burnside253/Adaptive
section
-- SPDX-License-Identifier: GPL-3.0-only



/-!
# Directional queries with a variable Thue–Morse index

Lengths are in letters. R and both thresholds are doubled. In the direction of
a query, p is the period of this site, q that of the next. At the boundary
duplicate the unique column. The right-to-left rule uses transposed tables.
-/

namespace Burnside253.Adaptive
open BurnsideOdd

structure Site where
  p : ℕ
  q : ℕ
  F : Bool → Bool → Bool → ℤ

namespace Site
variable (t : Site)
def H (n : ℤ) := n * (t.p : ℤ)
def R (n : ℤ) (l s b : Bool) := t.H n + t.F l s b - t.F l (!s) b
def G (n : ℤ) (s b : Bool) := min (t.R n false s b) (t.R n true s b)
def level (n : ℤ) (v : Bool) := if v then t.H n else t.H n + 24 * t.p
def pass (n : ℤ) (v s b : Bool) := decide (t.G n s b ≤ t.level n v)
def tick : ℕ := if t.q ≤ t.p then 1 else 0

structure Good (n : ℤ) : Prop where
  pos : 0 < t.p
  sum : ∀ l s b, t.H n - 20*t.p < t.F l s b + t.F l (!s) b ∧
    t.F l s b + t.F l (!s) b < t.H n + 20*t.p
  row : ∀ l l' s b, t.F l s b < t.F l' s b + 21*t.p
  col : ∀ l s b b', t.F l s b < t.F l s b' + 21*t.p
  small : t.q ≤ t.p → ∀ l s b b', t.F l s b < t.F l s b' + 12*t.p

variable {t} {n : ℤ} {s l b : Bool}

theorem G_le (l : Bool) (s b : Bool) : t.G n s b ≤ t.R n l s b := by
  cases l
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem pass_iff (v : Bool) : t.pass n v s b = true ↔ ∃ l, t.R n l s b ≤ t.level n v := by
  simp only [pass, decide_eq_true_eq, G, min_le_iff]
  exact ⟨fun h => h.elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩),
    fun ⟨l,h⟩ => by cases l; exact .inl h; exact .inr h⟩

theorem step (h : Good t n) (hs : t.q ≤ t.p) (l s b b' : Bool) :
    t.R n l s b < t.R n l s b' + 24*t.p := by
  have := h.small hs l s b b'
  have := h.small hs l (!s) b' b
  unfold R
  omega

theorem complement (t : Site) (n : ℤ) (l s b : Bool) :
    t.R n l s b + t.R n l (!s) b = 2*t.H n := by
  simp only [R, Bool.not_not]
  omega

theorem forced (h : Good t n) (hn : 232 ≤ n)
    (short : ∀ l b, t.F l s b < 94*t.p) (v b : Bool) :
    t.pass n v s b = true ∧ t.pass n v (!s) b = false := by
  have low (l : Bool) : t.R n l s b < 208*t.p := by
    have := short l b
    have := (h.sum l s b).1
    unfold R
    omega
  have bound : 232*(t.p : ℤ) ≤ t.H n := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg _)
  have pos := h.pos
  constructor
  · apply (pass_iff _).mpr
    refine ⟨false,?_⟩
    have := low false
    unfold level; split <;> omega
  · apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨l,hl⟩ := (pass_iff _).mp bad
    have := low l
    have := complement t n l s b
    unfold level at hl; split at hl <;> omega

theorem small_cell (h : Good t n) (hn : 232 ≤ n)
    (short : t.F l s b < 52*t.p) (v c : Bool) :
    t.pass n v s c = true ∧ t.pass n v (!s) c = false := by
  apply forced h hn _ v c
  intro l' b'
  have := h.row l' l s b'
  have := h.col l s b' b
  omega

def Continues (t : Site) (n : ℤ) (v s : Bool) : Prop :=
  t.pass n v s false ≠ t.pass n v s true

theorem sides {v : Bool} (hc : t.Continues n v s) :
    (∃ b l, t.R n l s b ≤ t.level n v) ∧ (∃ b, ∀ l, t.level n v < t.R n l s b) := by
  have eq : ∃ b b', t.pass n v s b = true ∧ t.pass n v s b' = false := by
    unfold Continues at hc
    cases h0 : t.pass n v s false <;> cases h1 : t.pass n v s true
    · exact (hc (h0.trans h1.symm)).elim
    · exact ⟨true,false,h1,h0⟩
    · exact ⟨false,true,h0,h1⟩
    · exact (hc (h0.trans h1.symm)).elim
  obtain ⟨b,b',yes,no⟩ := eq
  refine ⟨⟨b,(pass_iff _).mp yes⟩, b', fun l => ?_⟩
  exact lt_of_not_ge fun bad => Bool.noConfusion (((pass_iff _).mpr ⟨l,bad⟩).symm.trans no)

/-- On a non-increasing period edge, a continuing table determines the
threshold even if the requested bits at the two visits are different. -/
theorem unique (h : Good t n) (hs : t.q ≤ t.p) {v v' s s' : Bool}
    (hc : t.Continues n v s) (hc' : t.Continues n v' s') : v = v' := by
  have aux : ∀ x y, t.Continues n false x → t.Continues n true y → False := by
    intro x y hx hy
    obtain ⟨b,hb⟩ := (sides hx).2
    have e := hb false
    simp only [level, Bool.false_eq_true, ↓reduceIte] at hb
    by_cases eq : x = y
    · subst y
      obtain ⟨c,l,hl⟩ := (sides hy).1
      have := step h hs l x b c
      have := hb l
      simp [level] at hl
      omega
    · have e' : y = !x := by cases x <;> cases y <;> simp_all
      rw [e'] at hy
      obtain ⟨c,hc⟩ := (sides hy).2
      have := step h hs false x b c
      have := hb false
      have := complement t n false x c
      have hc0 := hc false
      simp [level] at hc0
      omega
  cases v <;> cases v'
  · rfl
  · exact (aux _ _ hc hc').elim
  · exact (aux _ _ hc' hc).elim
  · rfl

end Site

def ask (n : ℤ) : List Site → ℕ → Bool → Bool
  | [], _, _ => true
  | t :: ts, j, s =>
    if t.pass n (tm j) s false = t.pass n (tm j) s true then
      t.pass n (tm j) s false
    else ask n ts (j + t.tick) (t.pass n (tm j) s true)

variable {n : ℤ} {t : Site} {ts : List Site} {s b l : Bool}

/-- At index zero, a minimizing choice is admissible. On a growing edge the
success of the *actual* column continues with exactly the same initial index. -/
theorem winner (ht : t.Good n) (hcell : t.F l s b ≤ t.F l (!s) b)
    (hb : ask n ts 0 b = true) : ask n (t :: ts) 0 s = true := by
  have hR : t.R n l s b ≤ t.H n := by unfold Site.R; omega
  have yes : t.pass n false s b = true := by
    apply (Site.pass_iff _).mpr
    refine ⟨l, ?_⟩
    simp [Site.level]; omega
  rw [ask, tm_zero]
  by_cases hs : t.q ≤ t.p
  · have both (c : Bool) : t.pass n false s c = true := by
      apply (Site.pass_iff _).mpr
      refine ⟨l, ?_⟩
      have := t.step ht hs l s c b
      simp [Site.level]; omega
    simp only [both, ↓reduceIte]
  · have tick : t.tick = 0 := by simp [Site.tick,hs]
    rw [tick, Nat.add_zero]
    cases b <;> cases h0 : t.pass n false s false <;>
      cases h1 : t.pass n false s true <;> simp_all

theorem admitted (good : ∀ t ∈ ts, Site.Good t n) : ∃ b, ask n ts 0 b = true := by
  induction ts with
  | nil => exact ⟨false,rfl⟩
  | cons t ts ih =>
    obtain ⟨b,hb⟩ := ih fun x hx => good x (by simp [hx])
    have ht := good t (by simp)
    rcases le_total (t.F false false b) (t.F false true b) with h | h
    · exact ⟨false, winner (s := false) ht h hb⟩
    · exact ⟨true, winner (s := true) ht h hb⟩

theorem forced_response (ht : t.Good n) (hn : 232 ≤ n)
    (short : t.F l s b < 52*t.p) (j : ℕ) (x : Bool) (tail : List Site) :
    ask n (t :: tail) j x = (x == s) := by
  have hf := t.small_cell ht hn short (tm j) false
  have hg := t.small_cell ht hn short (tm j) true
  rw [ask]
  cases x <;> cases s <;> simp_all

/-- Deleting a forced site has exactly the effect of fixing its predecessor's
outgoing column, even if its query would otherwise have changed index. -/
theorem forced_delete (ht : t.Good n) (hn : 232 ≤ n)
    (short : t.F l s b < 52*t.p) (a : Site) (j : ℕ) (x : Bool) (tail : List Site) :
    ask n (a :: t :: tail) j x = a.pass n (tm j) x s := by
  rw [ask, forced_response ht hn short]
  cases s <;> cases a.pass n (tm j) x false <;> cases a.pass n (tm j) x true <;> decide

theorem cell_bound (ht : t.Good n) {v : Bool} (hc : t.Continues n v s)
    (a i c : Bool) : t.H n - 128*t.p < 2*t.F a i c := by
  obtain ⟨⟨b',l',h'⟩,b'',h''⟩ := Site.sides hc
  by_cases hs : i = s
  · subst i
    have := h'' a
    have := (ht.sum a s b'').1
    have := ht.col a s b'' c
    unfold Site.level Site.R at *
    split at * <;> omega
  · have he : i = !s := by cases i <;> cases s <;> simp_all
    subst i
    have := (ht.sum l' s b').1
    have := ht.col l' (!s) b' c
    have := ht.row l' a (!s) c
    unfold Site.level Site.R at h'
    split at h' <;> omega

end Burnside253.Adaptive
end

-- Burnside253/CornerOverlap
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Two overlaps on the *same* primitive periodic stream. When both
neighbours have periods just below 10p they impose two small periods.
A long enough intersection propagates the first period backwards over
a complete copy of the central period. -/
namespace Burnside253.Geometry
open BurnsideOdd
variable {α : Type} {x y z : Line α} {S : Family α}
  {l r a b s t u v d e j : ℕ}

/-- To test a shift of a periodic stream, one full period in any phase
suffices. -/
theorem Line.shift_bound (x : Line α) (hd : 0 < d)
    (agree : ∀ i, r ≤ i → i < r+x.p → x.letter (i+d) = x.letter i) : x.p ≤ d := by
  have tail : ∀ i, r ≤ i → x.letter (i+d) = x.letter i := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      by_cases small : i < r+x.p
      · exact agree i hi small
      have := x.pos
      let k := i-x.p
      have eq : i = k+x.p := by unfold k;omega
      rw [eq,Nat.add_right_comm,x.periodic,x.periodic]
      exact ih k (by omega) (by omega)
  apply x.least _ hd
  intro i
  have h := tail (i+r*x.p) (by have := Nat.le_mul_of_pos_right r x.pos;omega)
  rw [Nat.add_right_comm,periodic_add_mul x.periodic,periodic_add_mul x.periodic] at h
  exact h

/-- If the d-periodic interval to the right extends far enough across
the e-periodic one, slide every missing d-comparison forwards by e.
The two intervals are specified by the ranges of their comparisons. -/
theorem Line.two_shifts (x : Line α) (hd : 0 < d) (he : 0 < e)
    (first : ∀ i, l ≤ i → i < a → x.letter (i+d) = x.letter i)
    (second : ∀ i, r ≤ i → i < b → x.letter (i+e) = x.letter i)
    (meet : l+d ≤ b) (room : l+e ≤ a) (full : r+x.p ≤ a) : x.p ≤ d := by
  have extend (k : ℕ) : ∀ i, l-i ≤ k → r ≤ i → i < a → x.letter (i+d) = x.letter i := by
    induction k with
    | zero => exact fun i hi _ ha => first i (by omega) ha
    | succ k ih =>
      intro i hi hr ha
      by_cases hi' : l ≤ i
      · exact first i hi' ha
      calc
        _ = x.letter (i+d+e) := (second _ (by omega) (by omega)).symm
        _ = x.letter (i+e) := by
          rw [Nat.add_right_comm]
          exact ih _ (by omega) (by omega) (by omega)
        _ = _ := second _ hr (by omega)
  exact x.shift_bound (r:=r) hd (fun i lo hi => extend l i (by omega) lo (by omega))

/-- On a common reading, the neighbour period y.p provides the much
smaller shift 10p−y.p on x. The resulting comparison interval can be
moved forward by any number j of full periods. -/
theorem Match.short_shift (h : Match x y s u) (j : ℕ) (hd : y.p+d = 10*x.p) :
    ∀ i, s+j*x.p+y.p ≤ i → i < s+j*x.p+u → x.letter (i+d) = x.letter i := by
  intro i lo hi
  let k := i-j*x.p-y.p
  have eq : i = k+y.p+j*x.p := by unfold k; omega
  rw [eq,Nat.add_right_comm,periodic_add_mul x.periodic,periodic_add_mul x.periodic,
    Nat.add_assoc,hd,periodic_add_mul x.periodic]
  rw [h k (by omega) (by omega),h (k+y.p) (by omega) (by omega),y.periodic]

/-- Joint overlap estimate. For a central width W measured from s to
t+v, put B=(j+10)p. If W ≥ B, the sum u+v is strictly below W−B+21p.
This is stronger than adding two independent bounds of 11p. -/
theorem two_ends (hx : S.current x) (hy : S.current y) (hz : S.current z)
    (xy : x ≠ y) (xz : x ≠ z) (h : Match x y s u) (g : Match x z t v)
    (wide : s+j*x.p+10*x.p ≤ t+v) :
    s+j*x.p+u < t+11*x.p := by
  by_contra! bad
  obtain ⟨u₁,u₂,_⟩ := overlap hx hy xy h
  obtain ⟨v₁,v₂,_⟩ := overlap hx hz xz g
  have ly : y.p < 10*x.p := by
    by_contra! le
    exact S.exclude hx hy le s s (fun i hi => h _ (by omega) (by omega))
  have lz : z.p < 10*x.p := by
    by_contra! le
    exact S.exclude hx hz le t t (fun i hi => g _ (by omega) (by omega))
  let d := 10*x.p-y.p
  let e := 10*x.p-z.p
  have hd : y.p+d = 10*x.p := Nat.add_sub_of_le ly.le
  have he : z.p+e = 10*x.p := Nat.add_sub_of_le lz.le
  have first := h.short_shift j hd
  have second := g.short_shift 0 he
  rw [zero_mul,Nat.add_zero] at second
  have := x.two_shifts (by omega : 0 < d) (by omega : 0 < e) first second
    (by omega) (by omega) (by omega)
  omega

end Burnside253.Geometry
end

-- Burnside253/Clock
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Adaptive
open BurnsideOdd
variable {k : ℕ} {T : ℕ → Site} {J : ℕ → ℕ} {n : ℤ}

theorem tick_cycle (hk : 0 < k) (same : T k = T 0)
    (linked : ∀ i, i < k → (T i).q = (T (i+1)).p)
    (hj : ∀ i, i < k → J (i+1) = J i + (T i).tick) :
    J 0 < J k := by
  have aux : ∀ i, i ≤ k → J 0 ≤ J i ∧
      (J i = J 0 → (T 0).p + i ≤ (T i).p) := by
    intro i
    induction i with
    | zero => intro; simp
    | succ i ih =>
      intro hi
      obtain ⟨h1,h2⟩ := ih (by omega)
      have he := hj i hi
      unfold Site.tick at he
      have hl := linked i hi
      split at he <;> omega
  obtain ⟨h,h'⟩ := aux k le_rfl
  rw [same] at h'
  omega

theorem first_tick {a m : ℕ}
    (hj : ∀ i, i < m → J (i+1) = J i + (T i).tick)
    (lo : J 0 ≤ a) (hi : a < J m) : ∃ i, i < m ∧ J i = a ∧ (T i).q ≤ (T i).p := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm : a < J m
    · obtain ⟨i,hi',e,h⟩ := ih (fun i h => hj i (by omega)) hm
      exact ⟨i,by omega,e,h⟩
    · have he := hj m (Nat.lt_succ_self _)
      unfold Site.tick at he
      refine ⟨m,by omega,?_⟩
      split at he <;> omega

/-- A query cannot continue on three full repeats of linked tables.
The queried bits can be arbitrary, as can the starting index. -/
theorem no_three_blocks (hk : 0 < k)
    (same : ∀ i, i < 2*k → T (i+k) = T i)
    (linked : ∀ i, i < k → (T i).q = (T (i+1)).p)
    (hj : ∀ i, i < 3*k → J (i+1) = J i + (T i).tick)
    (good : ∀ i, i < 2*k → (T i).Good n)
    (cont : ∀ i, i < 3*k → ∃ s, (T i).Continues n (tm (J i)) s) : False := by
  have he := same 0 (by omega)
  rw [Nat.zero_add] at he
  have lt := tick_cycle hk he linked (J := J) (fun i hi => hj i (by omega))
  let d := J k - J 0
  have hd : 0 < d := by unfold d; omega
  have shift : ∀ i, i ≤ 2*k → J (i+k) = J i + d := by
    intro i
    induction i with
    | zero => rw [Nat.zero_add]; unfold d; omega
    | succ i ih =>
      intro h
      rw [show i+1+k = i+k+1 by omega, hj (i+k) (by omega), hj i (by omega),
        same i h, ih (by omega)]
      omega
  have hi := shift k (by omega)
  rw [show k+k = 2*k by omega] at hi
  apply tm_overlapFree d (J 0)
  refine ⟨hd,?_⟩
  intro j hj'
  obtain ⟨i,hip,eq,hq⟩ := first_tick (m := 2*k) (J := J) (T := T) (a := J 0+j)
    (fun i hi => hj i (by omega)) (by omega) (by unfold d at *; omega)
  obtain ⟨s,hc⟩ := cont i (by omega)
  obtain ⟨s',hc'⟩ := cont (i+k) (by omega)
  rw [same i hip, shift i (by omega)] at hc'
  rw [← eq]
  exact Site.unique (good i hip) hq hc hc'

theorem four_free {N L R : ℕ} (hk : 2 ≤ k) (hn : 9*k ≤ N)
    (hl : L ≤ 3*k+1) (hr : R ≤ 3*k+1) : L + R + 4 ≤ N := by omega

end Burnside253.Adaptive
end

-- Burnside253/Lyndon
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! An unbordered cyclic cut for a primitive line. We order only
letters that occur on the line, by the index of their first occurrence.
All statements used for transport are independent of that order. -/
namespace Burnside253.Geometry
open BurnsideOdd

variable {α : Type} {x y : Line α} {S : Family α} {s t u r : ℕ}

def Line.clean (x : Line α) (s : ℕ) : Prop :=
  ∀ d, 0 < d → d < x.p →
    ¬∀ i, i < d → x.letter (s+x.p+i-d) = x.letter (s+i)

def Line.rich (x : Line α) (s t : ℕ) : Prop :=
  ∃ a, s ≤ a ∧ a+46*x.p ≤ t ∧ x.clean a

theorem Line.clean_add (x : Line α) (s : ℕ) : x.clean (s+x.p) ↔ x.clean s := by
  unfold Line.clean
  have move (d i : ℕ) (le : d < x.p) :
      x.letter (s+x.p+x.p+i-d) = x.letter (s+x.p+i-d) := by
    rw [show s+x.p+x.p+i-d = s+x.p+i-d+x.p by omega, x.periodic]
  constructor <;> intro h d pos le bad <;> apply h d pos le <;> intro i hi
  · rw [move d i le, Nat.add_right_comm s x.p i, x.periodic]
    simpa only [Nat.add_right_comm s x.p i] using bad i hi
  · have e := bad i hi
    rw [move d i le, Nat.add_right_comm s x.p i, x.periodic] at e
    rw [Nat.add_right_comm s x.p i]
    exact e

theorem Line.clean_congr (x : Line α) {s t : ℕ} (eq : s%x.p = t%x.p) :
    x.clean s ↔ x.clean t := by
  have shift (a k : ℕ) : x.clean (a+k*x.p) ↔ x.clean a := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,x.clean_add,ih]
  rw [← shift s (t/x.p),← shift t (s/x.p)]
  have a := Nat.mod_add_div' s x.p
  have b := Nat.mod_add_div' t x.p
  rw [show s+t/x.p*x.p = t+s/x.p*x.p by omega]

namespace Lyndon
open Classical
private noncomputable def key (x : Line α) (a : α) : ℕ :=
  if h : ∃ i, x.letter i = a then Nat.find h else 0

private theorem key_inj (x : Line α) {i j : ℕ}
    (eq : key x (x.letter i) = key x (x.letter j)) : x.letter i = x.letter j := by
  have recovers (k : ℕ) : x.letter (key x (x.letter k)) = x.letter k := by
    have h : ∃ r, x.letter r = x.letter k := ⟨k,rfl⟩
    rw [key,dite_eq_left h]
    exact Nat.find_spec h
  exact (recovers i).symm.trans ((congrArg x.letter eq).trans (recovers j))

private def before (x : Line α) (s t : ℕ) : Prop :=
  ∃ j, key x (x.letter (s+j)) < key x (x.letter (t+j)) ∧
    ∀ i, i < j → x.letter (s+i) = x.letter (t+i)

private theorem before.trans {a b c : ℕ} (ab : before x a b) (bc : before x b c) :
    before x a c := by
  obtain ⟨j,hj,lj⟩ := ab
  obtain ⟨k,hk,lk⟩ := bc
  rcases lt_trichotomy j k with h|rfl|h
  · exact ⟨j, by rw [← lk j h]; exact hj,
      fun i hi => (lj i hi).trans (lk i (hi.trans h))⟩
  · exact ⟨j,hj.trans hk,fun i hi => (lj i hi).trans (lk i hi)⟩
  · exact ⟨k, by rw [lj k h]; exact hk,
      fun i hi => (lj i (hi.trans h)).trans (lk i hi)⟩

private theorem before.irrefl (x : Line α) (a : ℕ) : ¬before x a a := by
  rintro ⟨j,hj,_⟩
  exact (lt_irrefl _ hj)

private theorem least (x : Line α) (k : ℕ) :
    ∃ s, s ≤ k ∧ ∀ t, t ≤ k → ¬before x t s := by
  induction k with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intro t ht
    rw [show t = 0 by omega]
    exact before.irrefl _ _
  | succ k ih =>
    obtain ⟨s,low,h⟩ := ih
    by_cases lt : before x (k+1) s
    · refine ⟨k+1,le_rfl,?_⟩
      intro t ht bad
      rcases ht.eq_or_lt with rfl|small
      · exact before.irrefl _ _ bad
      · exact h t (by omega) (bad.trans lt)
    · refine ⟨s,by omega,?_⟩
      intro t ht bad
      rcases ht.eq_or_lt with rfl|small
      · exact lt bad
      · exact h t (by omega) bad

private theorem least_full (x : Line α) : ∃ s, s < x.p ∧ ∀ t, ¬before x t s := by
  obtain ⟨s,h,small⟩ := least x (x.p-1)
  have pos := x.pos
  refine ⟨s,by omega,?_⟩
  rintro t ⟨j,hj,eq⟩
  have move (i) : x.letter (t%x.p+i) = x.letter (t+i) := by
    rw [periodic_mod x.periodic (t%x.p+i), Nat.mod_add_mod, ← periodic_mod x.periodic (t+i)]
  have := Nat.mod_lt t pos
  exact small _ (by exact Nat.le_sub_one_of_lt this) ⟨j,by rw [move];exact hj,
    fun i hi => (move _).trans (eq i hi)⟩
end Lyndon

open Lyndon in
theorem Line.exists_clean (x : Line α) : ∃ s, s < x.p ∧ x.clean s := by
  classical
  obtain ⟨s,hs,least⟩ := least_full x
  refine ⟨s,hs,?_⟩
  intro d pos le square
  let t := s+x.p-d
  have back (i) : x.letter (t+i+d) = x.letter (s+i) := by
    rw [show t+i+d=s+i+x.p by unfold t;omega,x.periodic]
  have diff : ∃ j, x.letter (t+j) ≠ x.letter (s+j) := by
    by_contra! eq
    have cap := x.shift_bound (r:=t) pos (by
      intro i lo _
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le lo
      exact (back a).trans (eq a).symm)
    omega
  let j := Nat.find diff
  have ne : x.letter (t+j) ≠ x.letter (s+j) := Nat.find_spec diff
  have eq : ∀ i, i < j → x.letter (t+i) = x.letter (s+i) := by
    intro i hi
    exact of_not_not (Nat.find_min diff hi)
  have dj : d ≤ j := by
    by_contra! bad
    apply ne
    rw [show t+j = s+x.p+j-d by unfold t;omega]
    exact square _ bad
  rcases lt_trichotomy (key x (x.letter (t+j))) (key x (x.letter (s+j))) with lt|same|gt
  · exact least t ⟨j,lt,eq⟩
  · exact ne (key_inj x same)
  · apply least (s+d)
    refine ⟨j-d,?_,?_⟩
    · rw [show s+d+(j-d)=s+j by omega,← back (j-d),show t+(j-d)+d=t+j by omega]
      exact gt
    · intro i hi
      rw [show s+d+i=s+(i+d) by omega,← eq (i+d) (by omega),← Nat.add_assoc,back]

theorem Match.no_clean_right (h : Match x y s u) (hx : S.current x) (hy : S.current y)
    (ne : x ≠ y) (lo : s+10*x.p ≤ r) (hi : r ≤ s+u) : ¬x.clean r := by
  have lt : y.p < 10*x.p := by
    by_contra! le
    exact S.exclude hx hy le s s (fun i hlt => h _ (by omega) (by omega))
  let d := 10*x.p-y.p
  have hd : y.p+d = 10*x.p := Nat.add_sub_of_le lt.le
  have ov := (overlap hx hy ne h).2.1
  have sh := h.short_shift 0 hd
  rw [zero_mul,Nat.add_zero] at sh
  intro clean
  apply clean d (by omega) (by omega)
  intro i hlt
  rw [show r+x.p+i-d = r+i-d+x.p by omega,x.periodic]
  have eq := sh (r+i-d) (by omega) (by omega)
  rw [show r+i-d+d = r+i by omega] at eq
  exact eq.symm

theorem Match.no_clean_left (h : Match x y s u) (hx : S.current x) (hy : S.current y)
    (ne : x ≠ y) (lo : s ≤ r) (hi : r+10*x.p ≤ s+u) : ¬x.clean r := by
  intro clean
  apply h.no_clean_right hx hy ne (r:=r+10*x.p) (by omega) hi
  exact (x.clean_congr (by rw [Nat.add_mul_mod_self_right])).mpr clean

theorem Match.clean_left (h : Match x y s u) (hx : S.current x) (hy : S.current y)
    (ne : x ≠ y) (lo : s ≤ r) (clean : x.clean r) : s+u < r+10*x.p :=
  lt_of_not_ge (fun hi => h.no_clean_left hx hy ne lo hi clean)

theorem Match.clean_right (h : Match x y s u) (hx : S.current x) (hy : S.current y)
    (ne : x ≠ y) (hi : r ≤ s+u) (clean : x.clean r) : r < s+10*x.p :=
  lt_of_not_ge (fun lo => h.no_clean_right hx hy ne lo hi clean)

theorem Line.clean_mul (x : Line α) (s k : ℕ) : x.clean (s+k*x.p) ↔ x.clean s :=
  x.clean_congr (by rw [Nat.add_mul_mod_self_right])

theorem Line.exists_clean_at (x : Line α) (s : ℕ) :
    ∃ a, s ≤ a ∧ a < s+x.p ∧ x.clean a := by
  obtain ⟨a,lt,clean⟩ := x.exists_clean
  have q := Nat.mod_add_div' s x.p
  have r := Nat.mod_lt s x.pos
  rcases le_or_gt (s%x.p) a with le|gt
  · exact ⟨a+s/x.p*x.p,by omega,by omega,(x.clean_mul _ _).mpr clean⟩
  · exact ⟨a+s/x.p*x.p+x.p,by omega,by omega,
      (x.clean_add _).mpr ((x.clean_mul _ _).mpr clean)⟩

theorem Line.rich_of_long (x : Line α) (h : s+52*x.p ≤ t) : x.rich s t := by
  obtain ⟨a,lo,hi,clean⟩ := x.exists_clean_at s
  exact ⟨a,lo,by omega,clean⟩

theorem Line.rich_add (x : Line α) (s t : ℕ) :
    x.rich (s+x.p) (t+x.p) ↔ x.rich s t := by
  constructor
  · rintro ⟨a,lo,hi,clean⟩
    refine ⟨a-x.p,by omega,by omega,(x.clean_add _).mp ?_⟩
    rwa [Nat.sub_add_cancel (by omega : x.p ≤ a)]
  · rintro ⟨a,lo,hi,clean⟩
    exact ⟨a+x.p,by omega,by omega,(x.clean_add _).mpr clean⟩

theorem Line.clean_transfer (eq : x.p = y.p)
    (align : ∀ i, x.letter (s+i) = y.letter (t+i)) :
    x.clean s ↔ y.clean t := by
  have left (d i) (lt : d < x.p) :
      x.letter (s+x.p+i-d) = y.letter (t+y.p+i-d) := by
    rw [show s+x.p+i-d=s+(x.p+i-d) by omega,
      show t+y.p+i-d=t+(x.p+i-d) by omega,align]
  constructor <;> intro h d pos le bad <;> apply h d pos (by omega) <;> intro i hi
  · rw [left _ _ (by omega),align];exact bad i hi
  · rw [← left _ _ (by omega),← align];exact bad i hi

theorem Line.rich_transfer {a b : ℕ} (eq : x.p = y.p)
    (align : ∀ i, x.letter (s+i) = y.letter (t+i)) (len : s+b=t+a) :
    x.rich s a ↔ y.rich t b := by
  have e (i) : x.clean (s+i) ↔ y.clean (t+i) :=
    Line.clean_transfer eq (fun j => by rw [Nat.add_assoc,Nat.add_assoc,align])
  constructor
  · rintro ⟨r,lo,hi,clean⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact ⟨t+i,by omega,by omega,(e i).mp clean⟩
  · rintro ⟨r,lo,hi,clean⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact ⟨s+i,by omega,by omega,(e i).mpr clean⟩

end Burnside253.Geometry
end

-- Burnside253/Query
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Adaptive
open BurnsideOdd

def seg (T : ℕ → Site) : ℕ → ℕ → List Site
  | _, 0 => []
  | i, m+1 => T i :: seg T (i+1) m

def idx (T : ℕ → Site) (j : ℕ) : ℕ → ℕ
  | 0 => j
  | i+1 => idx T j i + (T i).tick

variable {n : ℤ} {T : ℕ → Site} {j a m k : ℕ} {left right : List Site} {s : Bool}

theorem continues_of_ne
    (h : ask n (seg T a m ++ left) (idx T j a) s ≠
         ask n (seg T a m ++ right) (idx T j a) s) :
    ∀ i, a ≤ i → i < a+m → ∃ b, (T i).Continues n (tm (idx T j i)) b := by
  induction m generalizing a s with
  | zero => intros; omega
  | succ m ih =>
    intro i lo hi
    have hc : (T a).Continues n (tm (idx T j a)) s := by
      intro he
      apply h
      simp only [seg, List.cons_append, ask, he, ↓reduceIte]
    by_cases e : i = a
    · subst i; exact ⟨s,hc⟩
    · unfold Site.Continues at hc
      simp only [seg, List.cons_append, ask, hc, ↓reduceIte] at h
      exact ih (a := a+1) h i (by omega) (by omega)

theorem independent (hk : 0 < k)
    (same : ∀ i, i < 2*k → T (i+k) = T i)
    (linked : ∀ i, i < k → (T i).q = (T (i+1)).p)
    (good : ∀ i, i < 2*k → (T i).Good n)
    (left right : List Site) (j : ℕ) (s : Bool) :
    ask n (seg T 0 (3*k) ++ left) j s = ask n (seg T 0 (3*k) ++ right) j s := by
  by_contra h
  exact no_three_blocks (J := idx T j) hk same linked (fun _ _ => rfl) good
    (fun i hi => continues_of_ne (a := 0) (j := j) h i (Nat.zero_le i) (by omega))

theorem congr_prefix
    (eq : ∀ j s, ask n left j s = ask n right j s)
    (pre : List Site) (j : ℕ) (x : Bool) :
    ask n (pre ++ left) j x = ask n (pre ++ right) j x := by
  induction pre generalizing j x with
  | nil => exact eq j x
  | cons a pre ih =>
    simp only [List.cons_append, ask]
    split
    · rfl
    · apply ih

def fixCol (a : Site) (b : Bool) (q : ℕ) : Site :=
  {a with q := q, F := fun l s _ => a.F l s b}

theorem erase {t : Site} {l b : Bool} (ht : t.Good n) (hn : 232 ≤ n)
    (short : t.F l s b < 52*t.p) (u : Site) (q : ℕ) (pre tail tail' : List Site)
    (j : ℕ) (x : Bool) :
    ask n (pre ++ u :: t :: tail) j x = ask n (pre ++ fixCol u s q :: tail') j x := by
  apply congr_prefix
  intro i y
  rw [forced_delete ht hn short, ask]
  exact (ite_eq_left (rfl : (fixCol u s q).pass n (tm i) y false =
    (fixCol u s q).pass n (tm i) y true)).symm

/-- The table from the last page of the 251 note. Units are single letters. -/
def example249 : Site where
  p := 20
  q := 21
  F l s b :=
    let f := 1877 - 419 * ((if l then 1 else 0 : ℤ) + (if b then 1 else 0))
    if s then 4581 - f else f

set_option maxRecDepth 4000 in
theorem example_good : example249.Good 249 := by
  constructor
  · decide
  · intro l s b; cases l <;> cases s <;> cases b <;> decide
  · intro l l' s b; cases l <;> cases l' <;> cases s <;> cases b <;> decide
  · intro l s b b'; cases l <;> cases s <;> cases b <;> cases b' <;> decide
  · intro bad; exact absurd bad (by decide)

theorem example_result :
    example249.F true false true = 1039 ∧
    example249.G 249 true false = 5807 ∧
    example249.G 249 true false ≤ 5820 ∧
    ∀ j tail, ask 249 (example249 :: tail) j true = false ∧
      ask 249 (example249 :: tail) j false = true := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro j tail
  have d := forced_response (s := false) (l := true) (b := true)
    example_good (by decide) (by decide) j
  exact ⟨d true tail,d false tail⟩

end Burnside253.Adaptive
end

-- Burnside253/WordCosts
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A word-level sufficient condition for the directed table bounds. -/
namespace Burnside253.Geometry
variable {α : Type} {S : Family α} {w v : List α} {x y z : Line α}
  {s e a b l c d : ℕ}

/-- On a non-increasing period edge the surviving endpoint costs less
than 12 periods, for both deletion and addition. -/
theorem cheap_end (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x) (hs : s < a) (he : e < b)
    (hlen : (s+31*x.p ≤ e ∨ s+20*x.p+(e-a) ≤ e)) :
    ∃ f, Run v x s f ∧ e < f+21*x.p ∧ f < e+21*x.p ∧
      (y.p ≤ x.p → e < f+12*x.p ∧ f < e+12*x.p) := by
  obtain ⟨f,g',stop,stay,keep,old,new,same⟩ := one_end_paid h g hx hs he hlen
  refine ⟨f,g',by omega,by omega,?_⟩
  intro cost
  have px := x.pos
  have eq := h.lengthEq
  by_cases early : e < l
  · have := same early; omega
  have ov := (g.ordered_overlap h.old hx h.oldCurrent hs he).2.2.1
  have left := h.oldCut
  have right := h.newCut
  have short := h.oldSide.bound hx
    (g.restrict (a := l) (b := min e a) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  have short' := h.newSide.bound hx
    (g'.restrict (a := l) (b := min f c) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  by_cases done : f ≤ c
  · omega
  by_cases hn : x = z
  · subst z
    exact (g'.right (h.newRead.at_pos f (by omega) stop)).elim
  have hm : Match x z c (f-c) :=
    g'.common h.newRead (by omega) (by omega) (by omega) (by omega)
  have := (overlap hx h.newCurrent hn hm).2.1
  omega

/-- A column switch, allowing equal lengths and the reverse orientation
of a turn. Orientation here refers to the before/after pair of words. -/
def Edit (S : Family α) (p q : ℕ) (X Y : ℤ) : Prop :=
  X = Y ∨ ∃ (w v : List α) (x y z : Line α) (s e a b l c d f : ℕ),
    x.p = p ∧ y.p = q ∧ LeftChange S w v y z a b l c d ∧
    Run w x s e ∧ S.current x ∧ s < a ∧ e < b ∧ (s+31*x.p ≤ e ∨ s+20*x.p+(e-a) ≤ e) ∧ Run v x s f ∧
    ((X = (e:ℤ)-s ∧ Y = (f:ℤ)-s) ∨ (Y = (e:ℤ)-s ∧ X = (f:ℤ)-s))

theorem Edit.bounds {p q : ℕ} {X Y : ℤ} (hp : 0 < p) (h : Edit S p q X Y) :
    X < Y+21*p ∧ (q ≤ p → X < Y+12*p) := by
  rcases h with eq|⟨w,v,x,y,z,s,e,a,b,l,c,d,f,rfl,rfl,h,g,hx,hs,he,hl,g',eq⟩
  · omega
  obtain ⟨u,gu,b₁,b₂,b₃⟩ := cheap_end h g hx hs he hl
  have ef : f = u := by
    rcases lt_trichotomy f u with less|eq|more
    · exact (g'.right (gu.at_pos f g'.order less)).elim
    · exact eq
    · exact (gu.right (g'.at_pos u gu.order more)).elim
  omega

theorem of_edits {t : Adaptive.Site} {n : ℤ} {pLeft : ℕ}
    (hp : 0 < t.p)
    (sum : ∀ l s b, t.H n - 20*t.p < t.F l s b + t.F l (!s) b ∧
      t.F l s b + t.F l (!s) b < t.H n + 20*t.p)
    (row : ∀ l l' s b, Edit S t.p pLeft (t.F l s b) (t.F l' s b))
    (col : ∀ l s b b', Edit S t.p t.q (t.F l s b) (t.F l s b')) : t.Good n :=
  ⟨hp,sum,fun l l' s b => ((row l l' s b).bounds hp).1,
    fun l s b b' => ((col l s b b').bounds hp).1,
    fun le l s b b' => ((col l s b b').bounds hp).2 le⟩

end Burnside253.Geometry

namespace Burnside253.Adaptive
open Geometry

/-- Pick a triple over the two admitted neighbour sets. A tie may be
resolved by either bit for this bound. Equivariance of a tie rule is separate. -/
structure Minimum (t : Site) (L R : Bool → Prop) (l s b : Bool) : Prop where
  left : L l
  right : R b
  low : ∀ i, L i → ∀ j, R j → ∀ x, t.F l s b ≤ t.F i x j

private theorem choose_bit (L : Bool → Prop) (ne : ∃ i, L i) (f : Bool → ℤ) :
    ∃ i, L i ∧ ∀ j, L j → f i ≤ f j := by
  by_cases h : L false
  · by_cases h' : L true
    · rcases le_total (f false) (f true) with le|le
      · exact ⟨false,h,by intro j hj; cases j <;> omega⟩
      · exact ⟨true,h',by intro j hj; cases j <;> omega⟩
    · exact ⟨false,h,by intro j hj; cases j; exact le_rfl; contradiction⟩
  · have hh : L true := by obtain ⟨i,hi⟩ := ne; cases i <;> tauto
    exact ⟨true,hh,by intro j hj; cases j; contradiction; exact le_rfl⟩

theorem minimum_exists (t : Site) {L R : Bool → Prop} (hl : ∃ i, L i) (hr : ∃ b, R b) :
    ∃ l s b, Minimum t L R l s b := by
  classical
  have bits : ∀ i j, ∃ x, ∀ y, t.F i x j ≤ t.F i y j := by
    intro i j
    obtain ⟨x,_,h⟩ := choose_bit (fun _ => True) ⟨false,trivial⟩ (fun s => t.F i s j)
    exact ⟨x,fun y => h y trivial⟩
  let s i j := (bits i j).choose
  have cols (i : Bool) := choose_bit R hr (fun j => t.F i (s i j) j)
  let b i := (cols i).choose
  obtain ⟨l,el,minl⟩ := choose_bit L hl (fun i => t.F i (s i (b i)) (b i))
  refine ⟨l,s l (b l),b l,el,(cols l).choose_spec.1,?_⟩
  intro i hi j hj x
  exact (minl i hi).trans (((cols i).choose_spec.2 j hj).trans ((bits i j).choose_spec x))

variable {t : Site} {n : ℤ} {L R : Bool → Prop} {l b s : Bool}

theorem accepted (good : t.Good n) (w : Minimum t L R l s b) {tail : List Site}
    (hr : ∀ j, R j → ask n tail 0 j = true) : ask n (t :: tail) 0 s = true :=
  winner good (w.low l w.left b w.right (!s)) (hr b w.right)

theorem sharp_output (good : t.Good n) (w : Minimum t L R l s b)
    (pL : ℕ) (row : pL ≤ t.p → ∀ i j x y, t.F i x y < t.F j x y + 12*t.p)
    {a c : Bool} (ha : L a) (hc : R c) :
    2*t.F a s c < t.H n + 62*t.p ∧
    ((pL ≤ t.p ∨ t.q ≤ t.p) → 2*t.F a s c < t.H n + 53*t.p) ∧
    (pL ≤ t.p → t.q ≤ t.p → 2*t.F a s c < t.H n + 44*t.p) := by
  have := w.low a ha c hc (!s)
  have := (good.sum a s c).2
  have := good.row a l s c
  have := good.col l s c b
  by_cases hl : pL ≤ t.p
  · have := row hl a l s c
    by_cases hr : t.q ≤ t.p
    · have := good.small hr l s c b
      omega
    · omega
  · by_cases hr : t.q ≤ t.p
    · have := good.small hr l s c b
      omega
    · omega

end Burnside253.Adaptive
end

-- Burnside253/Packing
section
-- Ported from Burnside367, changed Dec 2026. GPL-3.0-only. See CHANGES.md.



/-!
Integer version of the excess in §12.2. A disjoint family of periodic
subintervals earns the sum of max(0, floor(L/p) - 20).
Only one selected interval can cross a cut. Its cost is at most 21
(including rounding), or 10 at a short side.
-/
namespace Burnside253.Packing
open BurnsideOdd
variable {α : Type*} {S : Set (List α)} {X Y Z : List α}

inductive Earn (S : Set (List α)) : List α → ℕ → Prop
  | skip (X : List α) : Earn S X 0
  | block {a X : List α} {k : ℕ} (ha : a ∈ S) (hp : 0 < a.length) (h : FracPower a X)
      (hl : (k+20) * a.length ≤ X.length) : Earn S X k
  | join {U V : List α} {j k : ℕ} : Earn S U j → Earn S V k → Earn S (U ++ V) (j+k)

theorem Earn.bound {k} (e : Earn S X k) : k ≤ X.length := by
  induction e with
  | skip => omega
  | block ha hp h hl =>
    exact le_trans (Nat.le_add_right _ 20)
      ((Nat.le_mul_of_pos_right _ hp).trans hl)
  | join _ _ l r => rw [List.length_append]; omega

noncomputable def score (S : Set (List α)) (X : List α) : ℕ := by
  classical
  exact Nat.findGreatest (Earn S X) X.length

theorem optimal (S : Set (List α)) (X : List α) : Earn S X (score S X) := by
  classical
  by_cases h : score S X = 0
  · rw [h]; exact .skip X
  · exact Nat.findGreatest_of_ne_zero (P := Earn S X) (n := X.length) rfl h

theorem Earn.le {k} (e : Earn S X k) : k ≤ score S X := by
  classical
  by_contra! he
  exact Nat.findGreatest_is_greatest (P := Earn S X) he e.bound e

theorem add (S : Set (List α)) (X Y : List α) :
    score S X + score S Y ≤ score S (X ++ Y) :=
  (Earn.join (optimal S X) (optimal S Y)).le

theorem mono (S : Set (List α)) {U V : List α} (h : U <:+: V) : score S U ≤ score S V := by
  obtain ⟨L,R,rfl⟩ := h
  have h1 := add S L U
  have h2 := add S (L ++ U) R
  omega

theorem block_lt {a : List α} (ha : a ∈ S) (hp : 0 < a.length) (hf : FracPower a X) :
    X.length < (score S X + 21) * a.length := by
  by_contra! h
  have e : Earn S X (score S X + 1) := .block ha hp hf (by
    rw [show score S X + 1 + 20 = score S X + 21 by omega]; exact h)
  exact Nat.not_succ_le_self _ e.le

variable (rot : ∀ a ∈ S, ∀ k, a.rotate k ∈ S)
include rot

theorem zero {t : ℕ} (ht : t ≤ 20) (hs : Sec72.Free S t X) : score S X = 0 := by
  suffices aux : ∀ {U k}, Earn S U k → Sec72.Free S t U → k = 0 from aux (optimal S X) hs
  intro U k e
  induction e with
  | skip => intros; rfl
  | @block a U k ha hp hf hl =>
    intro h
    have h1 := Sec72.Free.bnd rot ha h U (List.infix_refl _) hf
    have h2 := Nat.mul_le_mul_right a.length (show t ≤ k+20 by omega)
    omega
  | @join U V j k _ _ ih1 ih2 =>
    intro h
    rw [ih1 (fun a ha hu => h a ha (hu.trans (List.prefix_append U V).isInfix)),
        ih2 (fun a ha hu => h a ha (hu.trans (List.suffix_append U V).isInfix))]

def Cost (S : Set (List α)) (X Y : List α) (c : ℕ) : Prop :=
  c = 21 ∨ ((c = 10 ∨ c = 20) ∧ (Sec72.Free S c X ∨ Sec72.Free S c Y))

omit rot in
theorem Cost.sub {c} (h : Cost S X Y c) {A B} (l : A <:+: X) (r : B <:+: Y) :
    Cost S A B c := by
  rcases h with h|⟨h,f|f⟩
  · exact .inl h
  · exact .inr ⟨h,.inl (fun a ha hu => f a ha (hu.trans l))⟩
  · exact .inr ⟨h,.inr (fun a ha hu => f a ha (hu.trans r))⟩

theorem split {c : ℕ} {Z : List α} {k} (e : Earn S Z k) :
    ∀ X Y, Z = X ++ Y → Cost S X Y c → k ≤ score S X + score S Y + c := by
  induction e with
  | skip => intros; omega
  | @block a U k ha hp hf hl =>
    rintro X Y rfl hc
    rw [List.length_append] at hl
    have f1 := Sec72.fracPower_infix hf (List.prefix_append X Y).isInfix
    have f2 := Sec72.fracPower_infix hf (List.suffix_append X Y).isInfix
    have b1 := block_lt ha hp f1
    have b2 := block_lt ha hp f2
    by_contra! bad
    have m := Nat.mul_le_mul_right a.length
      (show score S X + score S Y + c + 1 + 20 ≤ k+20 by omega)
    simp only [Nat.add_mul] at b1 b2 hl m
    rcases hc with rfl|⟨hc,h|h⟩
    · omega
    · have := Sec72.Free.bnd rot ha h X (List.infix_refl _) f1
      omega
    · have := Sec72.Free.bnd rot ha h Y (List.infix_refl _) f2
      omega
  | @join U V j k eu ev i1 i2 =>
    intro X Y h hc
    rcases List.append_eq_append_iff.mp h with ⟨A,hx,hv⟩|⟨A,hu,hy⟩
    · subst X
      have l := add S U A
      have r := i2 A Y hv (hc.sub (List.suffix_append _ _).isInfix (List.infix_refl _))
      have := eu.le
      omega
    · subst Y
      have r := add S A V
      have l := i1 X A hu (hc.sub (List.infix_refl _) (List.prefix_append _ _).isInfix)
      have := ev.le
      omega

theorem cut (X Y) : score S (X ++ Y) ≤ score S X + score S Y + 21 :=
  split rot (optimal S (X ++ Y)) X Y rfl (.inl rfl)

theorem left (hs : Sec72.Free S 10 X) : score S (X ++ Y) ≤ score S Y + 10 := by
  have h := split rot (optimal S (X ++ Y)) X Y rfl (c := 10) (.inr ⟨.inl rfl, .inl hs⟩)
  rw [zero rot (by decide) hs] at h
  omega

theorem right (hs : Sec72.Free S 10 Y) : score S (X ++ Y) ≤ score S X + 10 := by
  have h := split rot (optimal S (X ++ Y)) X Y rfl (c := 10) (.inr ⟨.inl rfl, .inr hs⟩)
  rw [zero rot (by decide) hs] at h
  omega

theorem two_sides (hX : Sec72.Free S 20 X) (hY : Sec72.Free S 20 Y) :
    score S (X ++ Y) ≤ 20 := by
  have h := split rot (optimal S (X ++ Y)) X Y rfl (c := 20) (.inr ⟨.inr rfl, .inl hX⟩)
  rw [zero rot le_rfl hX, zero rot le_rfl hY] at h
  omega

end Burnside253.Packing
end

-- Burnside253/Tight
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Adapted from Packing.lean. For eventual stabilization only the
short side of length less than ten periods must have zero score.
Thus we may score floor(length/period) minus nine. -/
namespace Burnside253.Tight
open BurnsideOdd
variable {α : Type*} {S : Set (List α)} {X Y Z : List α}

inductive Earn (S : Set (List α)) : List α → ℕ → Prop
  | skip (X : List α) : Earn S X 0
  | block {a X : List α} {k : ℕ} (ha : a ∈ S) (hp : 0 < a.length) (h : FracPower a X)
      (hl : (k+9) * a.length ≤ X.length) : Earn S X k
  | join {U V : List α} {j k : ℕ} : Earn S U j → Earn S V k → Earn S (U ++ V) (j+k)

theorem Earn.bound {k} (e : Earn S X k) : k ≤ X.length := by
  induction e with
  | skip => omega
  | block ha hp h hl =>
    exact le_trans (Nat.le_add_right _ 9)
      ((Nat.le_mul_of_pos_right _ hp).trans hl)
  | join _ _ l r => rw [List.length_append]; omega

noncomputable def score (S : Set (List α)) (X : List α) : ℕ := by
  classical
  exact Nat.findGreatest (Earn S X) X.length

theorem optimal (S : Set (List α)) (X : List α) : Earn S X (score S X) := by
  classical
  by_cases h : score S X = 0
  · rw [h]; exact .skip X
  · exact Nat.findGreatest_of_ne_zero (P := Earn S X) (n := X.length) rfl h

theorem Earn.le {k} (e : Earn S X k) : k ≤ score S X := by
  classical
  by_contra! he
  exact Nat.findGreatest_is_greatest (P := Earn S X) he e.bound e

theorem add (S : Set (List α)) (X Y : List α) :
    score S X + score S Y ≤ score S (X ++ Y) :=
  (Earn.join (optimal S X) (optimal S Y)).le

theorem mono (S : Set (List α)) {U V : List α} (h : U <:+: V) : score S U ≤ score S V := by
  obtain ⟨L,R,rfl⟩ := h
  have h1 := add S L U
  have h2 := add S (L ++ U) R
  omega

theorem block_lt {a : List α} (ha : a ∈ S) (hp : 0 < a.length) (hf : FracPower a X) :
    X.length < (score S X + 10) * a.length := by
  by_contra! h
  have e : Earn S X (score S X + 1) := .block ha hp hf (by
    rw [show score S X + 1 + 9 = score S X + 10 by omega]; exact h)
  exact Nat.not_succ_le_self _ e.le

variable (rot : ∀ a ∈ S, ∀ k, a.rotate k ∈ S)
include rot

theorem zero {t : ℕ} (ht : t ≤ 10) (hs : Sec72.Free S t X) : score S X = 0 := by
  suffices aux : ∀ {U k}, Earn S U k → Sec72.Free S t U → k = 0 from aux (optimal S X) hs
  intro U k e
  induction e with
  | skip => intros; rfl
  | @block a U k ha hp hf hl =>
    intro h
    have h1 := Sec72.Free.bnd rot ha h U (List.infix_refl _) hf
    by_contra! bad
    have h2 := Nat.mul_le_mul_right a.length (show t ≤ k+9 by omega)
    omega
  | @join U V j k _ _ ih1 ih2 =>
    intro h
    rw [ih1 (fun a ha hu => h a ha (hu.trans (List.prefix_append U V).isInfix)),
        ih2 (fun a ha hu => h a ha (hu.trans (List.suffix_append U V).isInfix))]

omit rot in
theorem split {Z : List α} {k} (e : Earn S Z k) :
    ∀ X Y, Z = X ++ Y → k ≤ score S X + score S Y + 10 := by
  induction e with
  | skip => intros; omega
  | @block a U k ha hp hf hl =>
    rintro X Y rfl
    rw [List.length_append] at hl
    have f1 := Sec72.fracPower_infix hf (List.prefix_append X Y).isInfix
    have f2 := Sec72.fracPower_infix hf (List.suffix_append X Y).isInfix
    have b1 := block_lt ha hp f1
    have b2 := block_lt ha hp f2
    by_contra! bad
    have m := Nat.mul_le_mul_right a.length
      (show score S X + score S Y + 10 + 1 + 9 ≤ k+9 by omega)
    simp only [Nat.add_mul] at b1 b2 hl m
    omega
  | @join U V j k eu ev i1 i2 =>
    intro X Y h
    rcases List.append_eq_append_iff.mp h with ⟨A,hx,hv⟩|⟨A,hu,hy⟩
    · subst X
      have l := add S U A
      have r := i2 A Y hv
      have := eu.le
      omega
    · subst Y
      have r := add S A V
      have l := i1 X A hu
      have := ev.le
      omega

omit rot in
theorem cut (X Y) : score S (X ++ Y) ≤ score S X + score S Y + 10 :=
  split (optimal S (X ++ Y)) X Y rfl


theorem right (hs : Sec72.Free S 10 Y) : score S (X ++ Y) ≤ score S X + 10 := by
  have h := cut (S:=S) X Y
  rw [zero rot le_rfl hs] at h
  omega

end Burnside253.Tight
end

-- Burnside253/Ends
section
-- Adapted from Burnside367, Dec 2026. GPL-3.0-only. See CHANGES.md.


/-!
# Two reductions in §13.4

All equalities of words below are literal list equalities. The only passage to
a group in this file uses the actual rank quotient by `T.N i`.
-/

namespace Burnside253

open BurnsideOdd

/-- Once the cross-splice at 10 and each one-copy extension at 11 are
canonical, the full conclusion of IH 11 holds for this period. -/
theorem splice10 {α : Type*} (C : Set (List α)) (a : List α)
    (cross : ∀ L₁ R₁ L₂ R₂ : List α,
      L₁ ++ (List.replicate 10 a).flatten ++ R₁ ∈ C →
      L₂ ++ (List.replicate 10 a).flatten ++ R₂ ∈ C →
      L₁ ++ (List.replicate 10 a).flatten ++ R₂ ∈ C)
    (extend : ∀ L R : List α, L ++ (List.replicate 10 a).flatten ++ R ∈ C →
      L ++ (List.replicate 11 a).flatten ++ R ∈ C)
    {L₁ R₁ L₂ R₂ : List α}
    (u : L₁ ++ (List.replicate 10 a).flatten ++ R₁ ∈ C)
    (v : L₂ ++ (List.replicate 10 a).flatten ++ R₂ ∈ C) :
    ∀ N, 10 ≤ N → L₁ ++ (List.replicate N a).flatten ++ R₂ ∈ C := by
  intro N hN
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 10 := ⟨N - 10, by omega⟩
  clear hN
  induction j with
  | zero => exact cross L₁ R₁ L₂ R₂ u v
  | succ j ih =>
    rw [flatten_replicate_add, ← List.append_assoc] at ih
    rw [show j + 1 + 10 = j + 11 by omega, flatten_replicate_add, ← List.append_assoc]
    exact extend _ _ ih

/-- A common sequence of tails forces literal powers. We compare lengths at
a shortest tail, so no order on infinite sequences is needed. -/
theorem suffix_powers {α : Type*} (P P' : List α) (Q : ℕ → List α) (M₀ : ℕ)
    (step : ∀ M, M₀ ≤ M → P ++ Q (M+1) = P' ++ Q M) :
    ∃ Y, P' = P ++ Y ∧
      ∀ M, M₀ ≤ M → Q M = (List.replicate (M - M₀) Y).flatten ++ Q M₀ := by
  obtain ⟨s, hs⟩ := Tower.exists_argmin (fun i => (Q (M₀ + i)).length)
  have hmin : (Q (M₀+s)).length ≤ (Q (M₀+s+1)).length := hs (s+1)
  have e := step (M₀+s) (by omega)
  have hlen := congrArg List.length e
  simp only [List.length_append] at hlen
  have hp : P <+: P' ++ Q (M₀+s) := ⟨_, e⟩
  obtain ⟨Y, hY⟩ := List.prefix_of_prefix_length_le hp (List.prefix_append _ _) (by omega)
  refine ⟨Y, hY.symm, ?_⟩
  have inc (M : ℕ) (hM : M₀ ≤ M) : Q (M+1) = Y ++ Q M := by
    have h := step M hM
    rw [← hY, List.append_assoc] at h
    exact List.append_cancel_left h
  intro M hM
  obtain ⟨d, rfl⟩ : ∃ d, M = M₀ + d := ⟨M - M₀, by omega⟩
  rw [Nat.add_sub_cancel_left]
  clear hM
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, inc _ (by omega), ih, List.replicate_succ,
      List.flatten_cons, List.append_assoc]

variable {m n τ δ : ℕ} {R : ℕ∞}

/-- Reduction for a single word. It suffices to have the common tails at
two consecutive powers. The resulting block is nonempty and is conjugate to
the input in the rank quotient, in the precise orientation of IH 13. -/
theorem canonical_powers_of_suffix (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    {a : Wd m} (ha : FreeGroup.mk a ^ n ∉ T.N i)
    {P P' : Wd m} {Q : ℕ → Wd m} {M₀ : ℕ}
    (pairs : ∀ M, M₀ ≤ M →
      T.can i (List.replicate M a).flatten = P ++ Q M ∧
      T.can i (List.replicate (M+1) a).flatten = P' ++ Q M) :
    ∃ Y : Wd m, P' = P ++ Y ∧ Y ≠ [] ∧
      (∀ M, M₀ ≤ M → T.can i (List.replicate M a).flatten =
        P ++ (List.replicate (M-M₀) Y).flatten ++ Q M₀) ∧
      (FreeGroup.mk P)⁻¹ * FreeGroup.mk a * FreeGroup.mk P * (FreeGroup.mk Y)⁻¹ ∈ T.N i := by
  obtain ⟨Y, hY, hQ⟩ := suffix_powers P P' Q M₀ fun M hM =>
    (pairs (M+1) (by omega)).1.symm.trans (pairs M hM).2
  let f := QuotientGroup.mk' (T.N i)
  have val (M : ℕ) :
      f (FreeGroup.mk (T.can i (List.replicate M a).flatten)) = f (FreeGroup.mk a) ^ M := by
    have e : f ((FreeGroup.mk (List.replicate M a).flatten)⁻¹ *
        FreeGroup.mk (T.can i (List.replicate M a).flatten)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (T.can_equiv hi _)
    rw [map_mul, map_inv, Tower.mk_flatten_replicate, map_pow] at e
    exact (inv_mul_eq_one.mp e).symm
  have e₀ := val M₀
  have e₁ := val (M₀+1)
  rw [(pairs M₀ le_rfl).1, ← FreeGroup.mul_mk, map_mul] at e₀
  rw [(pairs M₀ le_rfl).2, hY, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
    map_mul, map_mul, pow_succ', ← e₀] at e₁
  have conj : f (FreeGroup.mk a) =
      f (FreeGroup.mk P) * f (FreeGroup.mk Y) * (f (FreeGroup.mk P))⁻¹ := by
    calc
      _ = (f (FreeGroup.mk a) * (f (FreeGroup.mk P) * f (FreeGroup.mk (Q M₀)))) *
        (f (FreeGroup.mk (Q M₀)))⁻¹ * (f (FreeGroup.mk P))⁻¹ := by group
      _ = _ := by rw [← e₁]; group
  refine ⟨Y, hY, ?_, ?_, ?_⟩
  · intro hnil
    apply ha
    apply (QuotientGroup.eq_one_iff _).mp
    change f (FreeGroup.mk a ^ n) = 1
    rw [map_pow, conj, hnil, show FreeGroup.mk ([] : Wd m) = 1 from rfl,
      map_one, mul_one, mul_inv_cancel, one_pow]
  · intro M hM
    rw [(pairs M hM).1, hQ M hM, List.append_assoc]
  · apply (QuotientGroup.eq_one_iff _).mp
    change f ((FreeGroup.mk P)⁻¹ * FreeGroup.mk a * FreeGroup.mk P * (FreeGroup.mk Y)⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, conj]
    group

end Burnside253
end

-- Burnside253/WindowWords
section
/-!
# Translating actual runs in tenfold windows

Connect the absolute positions of Geometry and Windows with the
word definitions of BurnsideOdd. All phase shifts are explicit.
-/
namespace Burnside253.Windows
open BurnsideOdd Burnside253.Geometry
variable {α : Type} {x y : Line α} {w b : List α} {s t : Nat}

/-- Absolute phase r of the primitive stream b. -/
def lineOf (b : List α) (hb : Primitive b) (r : Nat) : Line α where
  letter i := b[(r+i)%b.length]'(Nat.mod_lt _ hb.length_pos)
  p := b.length
  pos := hb.length_pos
  periodic i := by simp [← Nat.add_assoc]
  least d hd h := by
    apply Nat.le_of_not_gt
    intro hlt
    apply hb.minimal_period_shift r d hd hlt
    intro i
    unfold pw
    rw [List.getElem?_eq_getElem (Nat.mod_lt _ hb.length_pos),
      List.getElem?_eq_getElem (Nat.mod_lt _ hb.length_pos)]
    exact congrArg some (h i)

theorem lineOf_pw (hb : Primitive b) (r i : Nat) :
    some ((lineOf b hb r).letter i) = pw b (r+i) :=
  (List.getElem?_eq_getElem (Nat.mod_lt _ hb.length_pos)).symm

/-- Move a sample at s to t by adjusting the phase of the entire line. -/
theorem align (hb : Primitive b) (r s t : Nat) :
    ∃ u, ∀ i, (lineOf b hb u).letter (t+i) = (lineOf b hb r).letter (s+i) := by
  have h : t ≤ t*b.length := Nat.le_mul_of_pos_right _ hb.length_pos
  refine ⟨r+s+(t*b.length-t),fun i => ?_⟩
  apply Option.some.inj
  rw [lineOf_pw, lineOf_pw, show r+s+(t*b.length-t)+(t+i) = r+(s+i)+t*b.length by omega]
  exact periodic_add_mul (x:=pw b) (pw_add_length b) _ _

/-- The three root properties used here. This does not require the
canonical choice, a quotient, or a completed rank induction. -/
structure Roots (α : Type) where
  set : Set (List α)
  primitive : ∀ b ∈ set, Primitive b
  rotate : ∀ b ∈ set, ∀ r, b.rotate r ∈ set
  free : ∀ b ∈ set, Sec72.Free set 10 b

namespace Roots
variable (D : Roots α)

def family : Family α where
  current x := ∃ b, ∃ h : b ∈ D.set, ∃ r, x = lineOf b (D.primitive b h) r
  exclude := by
    rintro _ _ ⟨b,hb,r,rfl⟩ ⟨c,hc,u,rfl⟩ le s t eq
    change 10*b.length ≤ c.length at le
    let v := (c.rotate (u+t)).take (10*b.length)
    have len : v.length = 10*b.length := by
      unfold v
      rw [List.length_take, List.length_rotate]; omega
    have frac : FracPower b v := by
      apply fracPower_of_letters (D.primitive b hb).length_pos (ρ:=r+s)
      intro i hi
      rw [len] at hi
      unfold v
      rw [List.getElem?_take_of_lt hi, ← pw_of_lt (by rw [List.length_rotate]; omega),
        Sec72.pw_rotate, show i+(u+t) = u+(t+i) by omega, ← lineOf_pw (D.primitive c hc),
        ← eq i hi, lineOf_pw, Nat.add_assoc]
    have := Sec72.Free.bnd D.rotate hb (D.free _ (D.rotate _ hc (u+t)))
      v (List.take_prefix _ _).isInfix frac
    omega

theorem translate (h : D.family.current x) (s t : Nat) :
    ∃ y, D.family.current y ∧ y.p = x.p ∧ ∀ i, y.letter (t+i) = x.letter (s+i) := by
  obtain ⟨c,hc,r,rfl⟩ := h
  obtain ⟨u,eq⟩ := align (D.primitive c hc) r s t
  exact ⟨_,⟨c,hc,u,rfl⟩,rfl,eq⟩

end Roots


variable {L M R : List α} {D : Roots α}

theorem at_middle (L M R : List α) {i : Nat} (h : i < M.length) :
    (L ++ M ++ R)[L.length+i]? = M[i]? := by
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- Concrete equivalence with the old fractional-power predicate. -/
theorem frac_iff (hb : Primitive b) (L M R : List α) :
    FracPower b M ↔
      ∃ r, Reads (L++M++R) (lineOf b hb r) L.length (L.length+M.length) := by
  constructor
  · intro f
    obtain ⟨r,hr⟩ := f.letters
    obtain ⟨u,hu⟩ := align hb r 0 L.length
    refine ⟨u,by omega,by simp only [List.length_append]; omega,?_⟩
    intro i hi he
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
    subst i
    rw [at_middle _ _ _ (by omega), hr _ (by omega), hu, Nat.zero_add, lineOf_pw]
  · rintro ⟨r,h⟩
    apply fracPower_of_letters hb.length_pos (ρ := r+L.length)
    intro i hi
    rw [← at_middle L M R hi, h.at_pos _ (by omega) (by omega), lineOf_pw, Nat.add_assoc]

/-- A 10-free word gives a 10-free side at its actual position. -/
theorem side_of_free (D : Roots α) (free : Sec72.Free D.set 10 M) (L R : List α) :
    Side D.family (L++M++R) L.length (L.length+M.length) := by
  rintro _ ⟨b,hb,r,rfl⟩ a t ha he eq
  change a+10*b.length ≤ L.length+M.length at he
  let v := (M.drop (a-L.length)).take (10*b.length)
  have len : v.length = 10*b.length := by
    unfold v; rw [List.length_take, List.length_drop]; omega
  have sub : v <:+: M := (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  have frac : FracPower b v := by
    apply fracPower_of_letters (D.primitive _ hb).length_pos (ρ := r+t)
    intro j hj
    rw [len] at hj
    unfold v
    rw [List.getElem?_take_of_lt hj, List.getElem?_drop, ← at_middle L M R (by omega),
      show L.length+(a-L.length+j) = a+j by omega, eq j hj, lineOf_pw, Nat.add_assoc]
  have := Sec72.Free.bnd D.rotate hb free v sub frac
  omega

section Tower
variable {m n i k : Nat} {N : ℕ∞} (T : Tower m n 10 0 N)
  (hn : 1 ≤ n) (rel : T.IH3At i)
  (indep : ∀ b ∈ (T.ctxS i 10).Root, Sec72.Free (T.ctxS i 10).Root 10 b)

/-- Specialize the root family using IH3 and the root exclusion lemma. -/
def rootsAt (hn : 1 ≤ n) (rel : T.IH3At i)
    (indep : ∀ b ∈ (T.ctxS i 10).Root, Sec72.Free (T.ctxS i 10).Root 10 b) :
    Roots (Fin m × Bool) where
  set := (T.ctxS i 10).Root
  primitive := fun _ h => T.root_primitive rel hn h
  rotate := by
    intro b hb r
    change (List.replicate n (b.rotate r)).flatten ∈ T.Rel i
    obtain ⟨k,hk⟩ := TowerGlue.exists_rotate_pow b n r
    rw [hk]
    exact rel.2.1 _ hb k
  free := indep

/-- A side of an earlier-rank triangle meets the hypotheses at any
later rank for which the new relations have IH3 and root exclusion. -/
theorem side_of_FreeMod {M : Wd m} (earlier : k < i)
    (free : FreeMod n T.Rel 10 k M) (L R : Wd m) :
    Side (rootsAt T hn rel indep).family (L++M++R) L.length (L.length+M.length) :=
  side_of_free _ (fun _ hb => T.freeMod_no_root_pow hn rel earlier free hb) L R

end Tower

/-- A single window of ten literal copies gives a reading of a primitive
stream of exactly that period, irrespective of outside letters. -/
theorem ten_reads (hb : Primitive b) (L R : List α) :
    ∃ V : Line α, V.p = b.length ∧
      Reads (L++(List.replicate 10 b).flatten++R) V L.length (L.length+10*b.length) := by
  have f : FracPower b (List.replicate 10 b).flatten := ⟨10,List.infix_refl _⟩
  obtain ⟨u,hu⟩ := (frac_iff hb L _ R).mp f
  rw [length_flatten_replicate] at hu
  exact ⟨_,rfl,hu⟩


section Copies
variable {q a v B d : Nat} {V : Line α}

/-- On the far right the run itself may extend beyond the window.
We only carry the right blocker when it is visible. -/
structure Tracks (D : Roots α) (w : List α) (q a v B d : Nat) : Prop where
  first : q < a
  last : a ≤ q+v
  pos : 0 < d
  copies : ∀ j, a+j*v < q+10*v →
    ∃ y, D.family.current y ∧ y.p = d ∧
      Reads w y (a+j*v) (min (a+j*v+B) (q+10*v)) ∧
      w[a+j*v-1]? ≠ some (y.letter (a+j*v-1)) ∧
      (a+j*v+B < q+10*v → w[a+j*v+B]? ≠ some (y.letter (a+j*v+B)))

/-- Recover a full residue family, keeping the two blocking letters.
In particular the representative for residue zero is q+v, never q. -/
theorem tracks (hw : Reads w V q (q+10*V.p)) (hx : D.family.current x)
    (run : Run w x s (s+B)) (hl : q < s) (hr : s+B < q+10*V.p) :
    ∃ a, Tracks D w q a V.p B x.p := by
  let a := q+1+(s-q-1)%V.p
  let k := (s-q-1)/V.p
  have left : q < a := by unfold a; omega
  have right : a ≤ q+V.p := by
    have := Nat.mod_lt (s-q-1) V.pos
    unfold a; omega
  have rep : s = a+k*V.p := by
    have := Nat.mod_add_div' (s-q-1) V.p
    unfold a k; omega
  refine ⟨a,left,right,x.pos,?_⟩
  intro j hj
  obtain ⟨y,cy,py,ey⟩ := D.translate hx (s-1) (a+j*V.p-1)
  have copy : ∀ i, i ≤ B+1 → a+j*V.p-1+i < q+10*V.p →
      w[a+j*V.p-1+i]? = w[s-1+i]? := by
    intro i hi he
    rw [hw.at_pos _ (by omega) he, hw.at_pos _ (by omega) (by omega)]
    rw [show a+j*V.p-1+i = a-1+i+j*V.p by omega,
        show s-1+i = a-1+i+k*V.p by omega,
        periodic_add_mul V.periodic, periodic_add_mul V.periodic]
  refine ⟨y,cy,py,⟨by omega,by have := hw.bound; omega,?_⟩,?_,?_⟩
  · intro i hi he
    let u := i-(a+j*V.p-1)
    have hu : a+j*V.p-1+u = i := by unfold u; omega
    have hcopy := copy u (by omega) (by omega)
    rw [hu] at hcopy
    rw [hcopy,run.at_pos _ (by omega) (by omega),← hu,ey]
  · have hcopy := copy 0 (by omega) (by omega)
    have hletter := ey 0
    simp only [Nat.add_zero] at hcopy hletter
    rw [hcopy,hletter]
    exact run.left _ (by omega)
  · intro endpt
    have hcopy := copy (B+1) (by omega) (by omega)
    have hletter := ey (B+1)
    rw [show a+j*V.p-1+(B+1) = a+j*V.p+B by omega,
      show s-1+(B+1) = s+B by omega] at hcopy hletter
    rw [hcopy,hletter]
    exact run.right

theorem Tracks.run (h : Tracks D w q a v B d) (j : Nat)
    (hj : a+j*v+B < q+10*v) :
    ∃ y, D.family.current y ∧ y.p = d ∧ Run w y (a+j*v) (a+j*v+B) := by
  obtain ⟨y,cy,py,ry,ly,hr⟩ := h.copies j (by omega)
  rw [Nat.min_eq_left (by omega)] at ry
  refine ⟨y,cy,py,ry,?_,hr hj⟩
  intro i hi
  rw [show i = a+j*v-1 by omega]
  exact ly

/-- All eight distinct starts strictly inside a tenfold window.
No disjointness is claimed: adjacent translated runs may overlap. -/
theorem eight (hw : Reads w V q (q+10*V.p)) (hx : D.family.current x)
    (run : Run w x s (s+B)) (hl : q < s) (hr : s+B < q+10*V.p)
    (len : B < 2*V.p) :
    ∃ a, q < a ∧ a ≤ q+V.p ∧
      Function.Injective (fun j : Fin 8 => a + j.val*V.p) ∧
      ∀ j : Fin 8, q < a+j.val*V.p ∧ a+j.val*V.p+B < q+10*V.p ∧
        ∃ y, D.family.current y ∧ y.p = x.p ∧ Run w y (a+j.val*V.p) (a+j.val*V.p+B) := by
  obtain ⟨a,h⟩ := tracks hw hx run hl hr
  have left := h.first
  have right := h.last
  refine ⟨a,left,right,?_,?_⟩
  · intro i j hij
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_right V.pos (Nat.add_left_cancel hij)
  · intro j
    have := Nat.mul_le_mul_right V.p (show j.val ≤ 7 by omega)
    exact ⟨by omega,by omega,h.run _ (by omega)⟩

/-- A run strictly inside a window cannot have the same phase and
period as the window: its left blocker is already a contradiction.
A run of measure at least 2 automatically has length below 2v. -/
theorem run_fit (hw : Reads w V q (q+10*V.p)) (run : Run w x s (s+B))
    (hl : q < s) (hr : s+B < q+10*V.p) :
    B < V.p+x.p ∧ (2*x.p ≤ B → B < 2*V.p) := by
  have neq : V ≠ x := by
    rintro rfl
    exact run.left (s-1) (by omega) (hw.at_pos _ (by omega) (by omega))
  have common : Match V x s B := by
    intro i hi hi'
    exact Option.some.inj ((hw.at_pos i (by omega) (by omega)).symm.trans (run.at_pos i hi hi'))
  have bd : B < V.p+x.p := Nat.lt_of_not_ge fun he => neq (eq_of_sum common he)
  omega
end Copies


section Bridges
variable {q a v B d l r : Nat} {V : Line α} {mark : Nat → Nat → Prop}

theorem Tracks.free (h : Tracks D w q a v B d) (side : Side D.family w l r)
    (hr : r ≤ q+10*v) : FreeSide a v B d l r := by
  intro j z zl zr jz jend
  have := h.pos
  obtain ⟨u,cu,pu,ru,_,_⟩ := h.copies j (by omega)
  apply side u cu z z zl (by omega)
  exact fun i hi => ru.at_pos _ (by omega) (by omega)

/-- The left blocker cannot be included in any current reading
which also includes the initial eleven periods. -/
theorem Tracks.no_left (h : Tracks D w q a v B d)
    (hb : 11*d ≤ B) (hy : D.family.current y) (read : Reads w y l r)
    (j : Nat) (left : l < a+j*v) (right : a+j*v+11*d ≤ r)
    (visible : a+j*v+11*d ≤ q+10*v) : False := by
  have := h.pos
  obtain ⟨u,cu,pu,ru,block,_⟩ := h.copies j (by omega)
  have common : Match u y (a+j*v) (11*d) := by
    intro i hi he
    exact Option.some.inj ((ru.at_pos i hi (by omega)).symm.trans
      (read.at_pos i (by omega) (by omega)))
  have eq : u = y := by
    by_contra e
    have bd := (overlap cu hy e common).1
    omega
  subst y
  exact block (read.at_pos _ (by omega) (by omega))

theorem Tracks.no_right (h : Tracks D w q a v B d)
    (hb : 11*d ≤ B) (hy : D.family.current y) (read : Reads w y l r)
    (j : Nat) (left : l+11*d ≤ a+j*v+B) (right : a+j*v+B < r)
    (visible : a+j*v+B < q+10*v) : False := by
  obtain ⟨u,cu,pu,run⟩ := h.run j visible
  have common : Match u y (a+j*v+B-11*d) (11*d) := by
    intro i hi he
    exact Option.some.inj ((run.at_pos i (by omega) (by omega)).symm.trans
      (read.at_pos i (by omega) (by omega)))
  have eq : u = y := by
    by_contra e
    have bd := (overlap cu hy e common).1
    omega
  subst y
  exact run.right (read.at_pos _ (by omega) (by omega))

theorem Tracks.flank (h : Tracks D w q a v B d)
    (hb : 11*d ≤ B) (hy : D.family.current y) (read : Reads w y l r)
    (hr : r ≤ q+10*v) : Flank a v d l r :=
  fun j left right => h.no_left hb hy read j left right (by omega)

/-- Local word data still needed from the marked turn comparison.
A mark in either operand is projected to [l,r). The last assumption
is the common-prefix conclusion for two adjacent separators. -/
structure ArmWords (D : Roots α) (w : List α) (l r c : Nat)
    (mark : Nat → Nat → Prop) : Prop where
  project : ∀ L R, mark L R → L < r → l < R →
    ∃ y, D.family.current y ∧ (l < L → R < r → L + c*y.p ≤ R) ∧ Reads w y (max l L) (min r R)
  short : ∀ y, D.family.current y → ∀ i e, l ≤ i → e ≤ r →
    Reads w y i e → e < i+c*y.p
  clear : ∀ y, D.family.current y → ∀ z, l ≤ z → z+20*y.p ≤ r →
    Reads w y z (z+20*y.p) → ∃ L R, mark L R ∧ L < z+20*y.p ∧ z < R
  proper : ∀ L R, mark L R → L < R

theorem Tracks.arm {c : Nat} (h : Tracks D w q a v B d)
    (hb : 11*d ≤ B) (arm : ArmWords D w l r c mark) (hr : r ≤ q+10*v) :
    Arm a v B d l r mark := by
  have hd := h.pos
  constructor
  · intro L R m hl he
    have := arm.proper L R m
    obtain ⟨y,cy,len,read⟩ := arm.project L R m (by omega) (by omega)
    rw [Nat.max_eq_right (Nat.le_of_lt hl),Nat.min_eq_right (Nat.le_of_lt he)] at read
    exact Nat.not_lt_of_ge (len hl he) (arm.short y cy _ _ (by omega) (by omega) read)
  · intro L R j m l₁ r₁ l₂ r₂
    obtain ⟨y,cy,_,read⟩ := arm.project L R m (by omega) (by omega)
    exact h.no_left hb cy read j (by omega) (by omega) (by omega)
  · intro L R j m l₁ r₁ l₂ r₂
    obtain ⟨y,cy,_,read⟩ := arm.project L R m (by omega) (by omega)
    exact h.no_right hb cy read j (by omega) (by omega) (by omega)
  · intro j z zl zr jz jend
    obtain ⟨u,cu,pu,ru,_,_⟩ := h.copies j (by omega)
    rw [← pu]
    exact arm.clear u cu z zl (by omega) (ru.restrict jz (by omega) (by omega))

end Bridges


section Max
variable {C : RankCtx α} {q B : Nat} {V : Line α}

/-- Above the 11-period overlap threshold, maximality on the specified
line implies maximality among *all* current roots, in the original sense. -/
theorem maxOcc_of_run (eqRoots : D.set = C.Root) (hx : D.family.current x)
    (run : Run (L++M++R) x L.length (L.length+M.length)) (len : 11*x.p ≤ M.length) :
    C.MaxOcc L M R := by
  constructor
  · obtain ⟨b,hb,r,rfl⟩ := hx
    exact ⟨b,eqRoots ▸ hb,(frac_iff (D.primitive _ hb) L M R).mpr ⟨r,run.toReads⟩⟩
  rintro u v L₀ R₀ he hf ⟨c,hc,fc⟩
  rw [← eqRoots] at hc
  obtain ⟨r,read⟩ := (frac_iff (D.primitive _ hc) L₀ (u++M++v) R₀).mp fc
  let y := lineOf c (D.primitive _ hc) r
  have hy : D.family.current y := ⟨c,hc,r,rfl⟩
  rw [show L₀++(u++M++v)++R₀ = L++M++R by rw [he,hf]; simp only [List.append_assoc],
      List.length_append,List.length_append] at read
  have hL : L.length = L₀.length+u.length := by rw [he,List.length_append]
  have cm : Match x y L.length M.length := by
    intro i hi he'
    exact Option.some.inj ((run.at_pos i hi he').symm.trans (read.at_pos i (by omega) (by omega)))
  have eq : x = y := by
    by_contra neq
    exact Nat.not_lt_of_ge len (overlap hx hy neq cm).1
  rw [eq] at run
  constructor
  · apply List.eq_nil_of_length_eq_zero
    by_contra! gt
    exact run.left (L.length-1) (by omega) (read.at_pos _ (by omega) (by omega))
  · apply List.eq_nil_of_length_eq_zero
    by_contra! gt
    exact run.right (read.at_pos _ (by omega) (by omega))

/-- Cut a concrete occurrence out of w, allowing occurrence boundaries
to coincide with either endpoint of the ambient word. -/
theorem split_run (eqRoots : D.set = C.Root) (hx : D.family.current x)
    (run : Run w x s (s+B)) (len : 11*x.p ≤ B) :
    ∃ L M R b, w = L++M++R ∧ L.length = s ∧ M.length = B ∧
      b ∈ C.Root ∧ b.length = x.p ∧ FracPower b M ∧ C.MaxOcc L M R := by
  let L := w.take s
  let M := (w.drop s).take B
  let R := (w.drop s).drop B
  have hw : w = L++M++R := by
    unfold L M R
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  have hlen := run.bound
  have left : L.length = s := by unfold L; rw [List.length_take]; omega
  have middle : M.length = B := by unfold M; rw [List.length_take,List.length_drop]; omega
  have run' : Run (L++M++R) x L.length (L.length+M.length) := by rw [← hw,left,middle]; exact run
  have maxOcc := maxOcc_of_run eqRoots hx run' (by omega)
  obtain ⟨b,hb,r,rfl⟩ := hx
  exact ⟨L,M,R,b,hw,left,middle,eqRoots ▸ hb,rfl,
    (frac_iff (D.primitive _ hb) L M R).mpr ⟨r,run'.toReads⟩,maxOcc⟩

/-- Eight distinct maximal occurrences in the original RankCtx. The
restrictions on the run are strict only at the two outer endpoints.
The bound B<2v is derived using the left blocker and primitivity. -/
theorem eight_maxOcc (eqRoots : D.set = C.Root)
    (hw : Reads w V q (q+10*V.p)) (hx : D.family.current x)
    (run : Run w x s (s+B)) (hl : q < s) (hr : s+B < q+10*V.p)
    (long : 11*x.p ≤ B) :
    ∃ a, q < a ∧ a ≤ q+V.p ∧
      Function.Injective (fun j : Fin 8 => a+j.val*V.p) ∧
      ∀ j : Fin 8, ∃ L M R b, w = L++M++R ∧ L.length = a+j.val*V.p ∧
        M.length = B ∧ q < L.length ∧ L.length+M.length < q+10*V.p ∧
        b ∈ C.Root ∧ b.length = x.p ∧ FracPower b M ∧ C.MaxOcc L M R := by
  have short := (run_fit hw run hl hr).2 (by omega)
  obtain ⟨a,h₁,h₂,inj,all⟩ := eight hw hx run hl hr short
  refine ⟨a,h₁,h₂,inj,fun j => ?_⟩
  obtain ⟨jl,jr,y,hy,py,ry⟩ := all j
  obtain ⟨L,M,R,b,eq,left,mid,hb,pb,frac,occ⟩ := split_run eqRoots hy ry (by omega)
  exact ⟨L,M,R,b,eq,left,mid,by omega,by omega,hb,pb.trans py,frac,occ⟩

end Max


section Literal
variable {C : RankCtx α} {V P Q : List α}

/-- In the opposite direction, maximality among all roots precludes
extending even one step on a known phased line. -/
theorem run_of_maxOcc (eqRoots : D.set = C.Root)
    (occ : C.MaxOcc L M R) (hb : b ∈ C.Root) (frac : FracPower b M) :
    ∃ x, D.family.current x ∧ x.p = b.length ∧
      Run (L++M++R) x L.length (L.length+M.length) := by
  rw [← eqRoots] at hb
  have prim := D.primitive b hb
  obtain ⟨r,rd⟩ := (frac_iff prim L M R).mp frac
  let x := lineOf b prim r
  refine ⟨x,⟨b,hb,r,rfl⟩,rfl,rd,?_,?_⟩
  · intro i hi hit
    let c := x.letter i
    have L0 : L = L.take i ++ [c] := by
      have h : i < L.length := by omega
      rw [List.getElem?_append_left (by rw [List.length_append]; omega),
        List.getElem?_append_left h] at hit
      have htake := List.take_add_one (l:=L) (i:=i)
      rw [hi,List.take_length,hit] at htake
      exact htake
    have f : FracPower b ([c]++M++[]) := by
      apply (frac_iff prim (L.take i) _ R).mpr
      have hlen : (L.take i).length = i := by rw [List.length_take]; omega
      refine ⟨r,?_⟩
      rw [List.append_nil, ← List.append_assoc, ← L0, hlen, List.length_append,
        List.length_singleton]
      refine ⟨by omega,by simp only [List.length_append]; omega,?_⟩
      intro j hj he
      by_cases e : j = i
      · exact e.symm ▸ hit
      · exact rd.at_pos j (by omega) (by omega)
    have bad := occ.2 [c] [] (L.take i) R L0 (by simp) ⟨b,eqRoots ▸ hb,f⟩
    exact List.cons_ne_nil _ _ bad.1
  · intro hit
    let c := x.letter (L.length+M.length)
    have R0 : R = [c] ++ R.drop 1 := by
      have h' := hit
      rw [List.getElem?_append_right (by rw [List.length_append]), List.length_append,
        Nat.sub_self] at h'
      cases R with
      | nil => simp at h'
      | cons u rest =>
        change some u = some c at h'
        rw [Option.some.inj h']
        rfl
    have f : FracPower b ([]++M++[c]) := by
      apply (frac_iff prim L _ (R.drop 1)).mpr
      refine ⟨r,?_⟩
      rw [List.nil_append, List.append_assoc L, List.append_assoc M [c], ← R0, ← List.append_assoc,
        List.length_append, List.length_singleton]
      refine ⟨by omega,?_,?_⟩
      · have nonempty : 0 < R.length := by
          have le := congrArg List.length R0
          simp only [List.length_append,List.length_singleton] at le
          omega
        simp only [List.length_append]; omega
      · intro j hj he
        by_cases e : j = L.length+M.length
        · subst j; exact hit
        · exact rd.at_pos j (by omega) (by omega)
    have bad := occ.2 [] [c] L (R.drop 1) (by simp) R0 ⟨b,eqRoots ▸ hb,f⟩
    exact List.cons_ne_nil _ _ bad.2


/-- The eight-position statement, entirely in the language of the old
Lean development. It works for any threshold at least eleven, including
both 52 and 52, and the shorter images of those marked turns. -/
theorem eight_literal (eqRoots : D.set = C.Root)
    (hV : Primitive V) (window : L++M++R = P++(List.replicate 10 V).flatten++Q)
    (occ : C.MaxOcc L M R) (hb : b ∈ C.Root) (frac : FracPower b M)
    (left : P.length < L.length) (right : L.length+M.length < P.length+10*V.length)
    (long : 11*b.length ≤ M.length) :
    ∃ a, P.length < a ∧ a ≤ P.length+V.length ∧
      Function.Injective (fun j : Fin 8 => a+j.val*V.length) ∧
      ∀ j : Fin 8, ∃ L' M' R' b', L++M++R = L'++M'++R' ∧ L'.length = a+j.val*V.length ∧
        M'.length = M.length ∧ P.length < L'.length ∧
        L'.length+M'.length < P.length+10*V.length ∧
        b' ∈ C.Root ∧ b'.length = b.length ∧ FracPower b' M' ∧ C.MaxOcc L' M' R' := by
  obtain ⟨x,hx,px,run⟩ := run_of_maxOcc eqRoots occ hb frac
  obtain ⟨v,pv,read⟩ := ten_reads hV P Q
  rw [← window,← pv] at read
  rw [← pv] at right
  rw [← px] at long
  rw [← pv,← px]
  exact eight_maxOcc eqRoots read hx run left right long

end Literal


section Combine
variable {q B c : Nat} {V : Line α}

/-- The word hypotheses for the nine-piece estimate. The threshold
appears only in the two arms. The same theorem can therefore be
applied at either marking threshold. -/
structure Partition (D : Roots α) (w : List α) (q v c : Nat) where
  x₁ : Nat
  x₂ : Nat
  x₃ : Nat
  x₄ : Nat
  x₅ : Nat
  x₆ : Nat
  x₇ : Nat
  x₈ : Nat
  markL : Nat → Nat → Prop
  markR : Nat → Nat → Prop
  order : q ≤ x₁ ∧ x₁ ≤ x₂ ∧ x₂ ≤ x₃ ∧ x₃ ≤ x₄ ∧ x₄ ≤ x₅ ∧ x₅ ≤ x₆ ∧
    x₆ ≤ x₇ ∧ x₇ ≤ x₈ ∧ x₈ ≤ q+10*v
  left : ∃ y, D.family.current y ∧ Reads w y q x₁
  outL : Side D.family w x₁ x₂
  armL : ArmWords D w x₂ x₃ c markL
  U : Side D.family w x₃ x₄
  P : (∃ y, D.family.current y ∧ Reads w y x₄ x₅) ∨ Side D.family w x₄ x₅
  W : Side D.family w x₅ x₆
  armR : ArmWords D w x₆ x₇ c markR
  outR : Side D.family w x₇ x₈
  right : ∃ y, D.family.current y ∧ Reads w y x₈ (q+10*v)

/-- With this partition a strictly internal maximal run is short.
The only remaining nonlocal arm assumption is comparison across two
separators (the field `clear`), in addition to shortness of readings. -/
theorem run_bound (p : Partition D w q V.p c)
    (hw : Reads w V q (q+10*V.p)) (hx : D.family.current x)
    (run : Run w x s (s+B)) (hl : q < s) (hr : s+B < q+10*V.p) :
    B < 22*x.p ∧ (21*x.p ≤ V.p → B < 21*x.p) := by
  by_cases short : B < 11*x.p
  · omega
  have h : 11*x.p ≤ B := by omega
  obtain ⟨a,tr⟩ := tracks hw hx run hl hr
  have fit := (run_fit hw run hl hr).1
  have order := p.order
  obtain ⟨u,hu,ru⟩ := p.left
  obtain ⟨y,hy,ry⟩ := p.right
  have middle : Flank a V.p x.p p.x₄ p.x₅ ∨ FreeSide a V.p B x.p p.x₄ p.x₅ := by
    rcases p.P with ⟨z,hz,rz⟩ | side
    · exact .inl (tr.flank h hz rz (by omega))
    · exact .inr (tr.free side (by omega))
  let np : NinePieces q a V.p B x.p :=
    ⟨p.x₁,p.x₂,p.x₃,p.x₄,p.x₅,p.x₆,p.x₇,p.x₈,p.markL,p.markR,p.order,
      tr.flank h hu ru (by omega),tr.free p.outL (by omega),
      tr.arm h p.armL (by omega),tr.free p.U (by omega),middle,
      tr.free p.W (by omega),tr.arm h p.armR (by omega),tr.free p.outR (by omega),
      tr.flank h hy ry (by omega)⟩
  exact ⟨rigid_run_22 np tr.first tr.last x.pos fit,
    rigid_run_21 np tr.first tr.last x.pos fit⟩

end Combine


section Stream
variable {V : Line α} {q B c : Nat}

/-- Maximal extension on both sides, terminating by movement of
the left boundary and then the remaining right-hand length. -/
theorem maximal (h : Reads w x s t) :
    ∃ l r, l ≤ s ∧ t ≤ r ∧ Run w x l r := by
  induction s generalizing t with
  | zero =>
    obtain ⟨r,hr,run⟩ := extend_right h (by intros; omega)
    exact ⟨_,_,Nat.le_refl _,hr,run⟩
  | succ s ih =>
    by_cases yes : w[s]? = some (x.letter s)
    · have rd : Reads w x s t := by
        refine ⟨by have := h.order; omega,h.bound,?_⟩
        intro i hi he
        by_cases eq : i=s
        · rw [eq]; exact yes
        · exact h.at_pos i (by omega) he
      obtain ⟨l,r,hl,hr,run⟩ := ih rd
      exact ⟨l,r,by omega,hr,run⟩
    · obtain ⟨r,hr,run⟩ := extend_right h (by
        intro i hi
        rw [show i=s by omega]; exact yes)
      exact ⟨_,_,Nat.le_refl _,hr,run⟩

/-- Normalize a phase to any prescribed complete turn of V. -/
theorem shift (V : Line α) (s a : Nat) :
    ∃ t, a ≤ t ∧ t < a+V.p ∧ ∀ i, V.letter (t+i) = V.letter (s+i) := by
  let m := s+a*V.p-a
  let t := a+m%V.p
  have h := Nat.mod_lt m V.pos
  refine ⟨t,by unfold t; omega,by unfold t; omega,?_⟩
  intro i
  have le : a ≤ a*V.p := Nat.le_mul_of_pos_right _ V.pos
  have eq : t+i+m/V.p*V.p = s+i+a*V.p := by
    have hh := Nat.mod_add_div' m V.p
    have hm : m + a = s+a*V.p := by unfold m; omega
    unfold t; omega
  rw [← periodic_add_mul V.periodic (t+i) (m/V.p),eq,periodic_add_mul V.periodic]

/-- Move a long reading of the infinite stream to the fourth turn
of the finite window. Its maximal extension cannot escape the window. -/
theorem inside_of_match (hw : Reads w V q (q+10*V.p))
    (foreign : ¬D.family.current V) (hx : D.family.current x)
    (h : Match V x s B) (long : 2*x.p ≤ B) :
    ∃ y l n, D.family.current y ∧ y.p = x.p ∧ B ≤ n ∧ q < l ∧
      l+n < q+10*V.p ∧ Run w y l (l+n) := by
  have short : B < V.p+x.p := by
    apply Nat.lt_of_not_ge
    intro len
    exact foreign (eq_of_sum h len ▸ hx)
  obtain ⟨t,tl,tr,vt⟩ := shift V s (q+3*V.p)
  obtain ⟨y,cy,py,yt⟩ := D.translate hx s t
  have rd : Reads w y t (t+B) := by
    refine ⟨by omega,by have := hw.bound; omega,?_⟩
    intro i hi he
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [hw.at_pos _ (by omega) (by omega),vt,yt,h _ (by omega) (by omega)]
  obtain ⟨l,r,hl,hr,run⟩ := maximal rd
  have bound : min r (q+10*V.p) - max l q < V.p+y.p := by
    apply Nat.lt_of_not_ge
    intro le
    have cm : Match V y (max l q) (min r (q+10*V.p) - max l q) :=
      hw.common run.toReads (by omega) (by omega) (by omega) (by omega)
    exact foreign (eq_of_sum cm le ▸ cy)
  refine ⟨y,l,r-l,cy,py,by omega,by omega,by omega,?_⟩
  rw [Nat.add_sub_of_le (show l ≤ r by omega)]
  exact run

/-- The stream version, including portions crossing the seam. -/
theorem stream_bound (p : Partition D w q V.p c) (hw : Reads w V q (q+10*V.p))
    (foreign : ¬D.family.current V) (hx : D.family.current x)
    (h : Match V x s B) : B < 22*x.p ∧ (21*x.p ≤ V.p → B < 21*x.p) := by
  by_cases long : 2*x.p ≤ B
  · obtain ⟨y,l,n,cy,py,len,hl,hr,run⟩ := inside_of_match hw foreign hx h long
    have := run_bound p hw cy run hl hr
    omega
  · omega


/-- Exclusion of a new root in the window implies exclusion of its
stream in every phase. The key is literal rotation of a primitive root. -/
theorem foreign_of_nonroot (hb : b ∉ D.set)
    (hV : V.p = b.length)
    (hw : Reads (L++(List.replicate 10 b).flatten++R) V L.length (L.length+10*b.length)) :
    ¬D.family.current V := by
  rintro ⟨d,hd,r,rfl⟩
  change d.length = b.length at hV
  rw [← length_flatten_replicate] at hw
  have frac := (frac_iff (D.primitive _ hd) L (List.replicate 10 b).flatten R).mpr ⟨r,hw⟩
  obtain ⟨k,eq⟩ := Sec72.eq_rotate_pow_of_frac (k:=10) frac
    (by rw [length_flatten_replicate,hV])
  have rot := TowerGlue.flatten_replicate_inj (by decide : 1 ≤ 10) eq
  exact hb (rot ▸ D.rotate d hd k)

/-- The precise interior exclusion required from the marked-turn theorem. -/
def NoInner (C : RankCtx α) (w : List α) (q v c : Nat) : Prop :=
  ∀ L M R b, w = L++M++R → C.MaxOcc L M R → b ∈ C.Root → FracPower b M →
    q < L.length → L.length+M.length < q+10*v → M.length < c*b.length

/-- If there are no strictly internal c-marks on the finite word, the
whole periodic stream is c-free. This works for every c≥11. -/
theorem stream_free {C : RankCtx α} (eqRoots : D.set = C.Root)
    (hw : Reads w V q (q+10*V.p)) (foreign : ¬D.family.current V)
    (none : NoInner C w q V.p c) (threshold : 11 ≤ c)
    (hx : D.family.current x) (h : Match V x s B) : B < c*x.p := by
  apply Nat.lt_of_not_ge
  intro len
  have lo := Nat.mul_le_mul_right x.p threshold
  obtain ⟨y,l,n,cy,py,bnd,hl,hr,run⟩ := inside_of_match hw foreign hx h (by omega)
  obtain ⟨P,M,Q,b,eq,p₁,p₂,hb,pb,frac,maxOcc⟩ := split_run eqRoots cy run (by omega)
  have short := none _ _ _ _ eq maxOcc hb frac (by omega) (by omega)
  rw [pb,py] at short
  omega

/-- The "short" field for any arm lying in the window. -/
theorem arm_short {C : RankCtx α} (eqRoots : D.set = C.Root)
    (hw : Reads w V q (q+10*V.p)) (foreign : ¬D.family.current V)
    (none : NoInner C w q V.p c) (threshold : 11 ≤ c)
    (hx : D.family.current x) (h : Reads w x s t) (left : q ≤ s)
    (right : t ≤ q+10*V.p) : t < s+c*x.p := by
  have cm : Match V x s (t-s) := hw.common h left (Nat.le_refl _) right (Nat.le_refl _)
  have := stream_free eqRoots hw foreign none threshold hx cm
  omega
end Stream



section Projection
variable {C : RankCtx α} {q l r c : Nat} {V : Line α} {mark : Nat → Nat → Prop}

/-- The visible intersection [i,e) of an operand's mark with an arm.
Use the offset k in the original marked word. This handles even the
case when its uncut start would have a negative coordinate in w. -/
def VisibleMark (C : RankCtx α) (w : List α) (l r c i e : Nat) : Prop :=
  l ≤ i ∧ i < e ∧ e ≤ r ∧
    ∃ L M R b k, C.MaxOcc L M R ∧ b ∈ C.Root ∧ FracPower b M ∧ c*b.length ≤ M.length ∧
      k + (e-i) ≤ M.length ∧ (l < i → k = 0) ∧ (e < r → k + (e-i) = M.length) ∧
      ∀ j, j < e-i → w[i+j]? = M[k+j]?

/-- Supply the coordinate and length clauses of an arm from literal
clipped marks. The remaining input `separators` is the common-prefix
comparison lemma; this theorem does not assume it has been proved. -/
theorem projected_arm (eqRoots : D.set = C.Root)
    (hw : Reads w V q (q+10*V.p)) (foreign : ¬D.family.current V)
    (none : NoInner C w q V.p c) (threshold : 11 ≤ c)
    (left : q ≤ l) (right : r ≤ q+10*V.p)
    (visible : ∀ i e, mark i e → VisibleMark C w l r c i e)
    (separators : ∀ y, D.family.current y → ∀ z, l ≤ z → z+20*y.p ≤ r →
      Reads w y z (z+20*y.p) → ∃ L R, mark L R ∧ L < z+20*y.p ∧ z < R) :
    ArmWords D w l r c mark := by
  refine ⟨?_,?_,separators,fun i e m => (visible i e m).2.1⟩
  · intro i e m _ _
    obtain ⟨li,ie,er,L,M,R,b,k,_,hb,frac,len,klen,k₀,k₁,letters⟩ := visible i e m
    rw [← eqRoots] at hb
    have prim := D.primitive _ hb
    obtain ⟨u,rd⟩ := frac.letters
    obtain ⟨v,phase⟩ := align prim u k i
    rw [Nat.max_eq_right li,Nat.min_eq_right er]
    refine ⟨lineOf b prim v,⟨b,hb,v,rfl⟩,?_,⟨Nat.le_of_lt ie,by have := hw.bound; omega,?_⟩⟩
    · intro il re
      change i+c*b.length ≤ e
      have h₀ := k₀ il
      have h₁ := k₁ re
      omega
    · intro t hi ht
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [letters _ (by omega),rd _ (by omega),phase,lineOf_pw]
  · intro y cy i e il re read
    exact arm_short eqRoots hw foreign none threshold cy read (by omega) (by omega)
end Projection

end Burnside253.Windows
end

-- Burnside253/Selection
section
-- SPDX-License-Identifier: GPL-3.0-only
-- December 2026. Uses the list lemmas in BurnsideOdd.Section41.




/-! The same rule at every rank after the first. In particular, a cyclic
tenth power of a letter is allowed when that letter has already been
listed. No assumption of the inherited RelSpecAt 2 is made. -/

namespace Burnside253.Selection
open BurnsideOdd

variable {m n i : ℕ} {R : ℕ∞} (T : TowerFull m n 10 0 R)

def Fresh (i : ℕ) (a : Wd m) : Prop :=
  ∀ j, j ≤ i → (List.replicate n a).flatten ∉ T.Rel j

def Resolved (i : ℕ) (a : Wd m) : Prop :=
  ∀ b : Wd m, Primitive b → CycContains a (List.replicate 10 b).flatten →
    ∃ j, 1 ≤ j ∧ j ≤ i ∧ (List.replicate n b).flatten ∈ T.Rel j

/-- The three clauses of the uniform rule. -/
structure Root (i : ℕ) (a : Wd m) : Prop where
  prim : Primitive a
  red : CycRed a
  fresh : Fresh T i a
  long : ∃ W ∈ T.Can i, (List.replicate (10*n) a).flatten <:+: W
  resolved : Resolved T i a

def nextRel (i : ℕ) : Set (Wd m) :=
  {w | ∃ a, Root T i a ∧ w = (List.replicate n a).flatten}

variable {T} {a b V W x y c : Wd m}

theorem root_iff (hn : 1 ≤ n) :
    (List.replicate n a).flatten ∈ nextRel T i ↔ Root T i a := by
  constructor
  · rintro ⟨b,hb,he⟩
    rw [TowerGlue.flatten_replicate_inj hn he]
    exact hb
  · exact fun h => ⟨a,h,rfl⟩

theorem fresh_of_positive (hn : 1 ≤ n) (hp : Primitive a)
    (h : ∀ j, 1 ≤ j → j ≤ i → (List.replicate n a).flatten ∉ T.Rel j) :
    Fresh T i a := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | pos
  · rw [T.ih3_zero]
    exact fun hmem => S41.pow_ne_nil (List.length_pos_iff.mp hp.length_pos) hn
      (Set.mem_singleton_iff.mp hmem)
  · exact h _ pos hj

theorem square (a : Wd m) : a ++ a <:+: (List.replicate 10 a).flatten := by
  have h := S41.pow_prefix_pow a (by decide : 2 ≤ 10)
  rw [S41.pow_two] at h
  exact h.isInfix

theorem Root.short (h : Root T i a) (hn : 1 ≤ n) :
    ∃ U ∈ T.Can i, (List.replicate 10 a).flatten <:+: U := by
  obtain ⟨U,hu,hin⟩ := h.long
  exact ⟨U,hu,(S41.pow_prefix_pow a (by omega)).isInfix.trans hin⟩

theorem root_of_resolved (hn : 1 ≤ n) (hi : (i : ℕ∞) ≤ R) (hp : Primitive V)
    (hf : Fresh T i V) (hw : W ∈ T.Can i) (hin : (List.replicate 10 V).flatten <:+: W)
    (hr : Resolved T i V) : Root T i V := by
  have hc : CycRed V :=
    FreeGroup.IsReduced.infix (T.toTower.mem_can_isReduced hi hw) ((square V).trans hin)
  refine ⟨hp,hc,hf,?_,hr⟩
  obtain ⟨L,U,rfl⟩ := hin
  have h := T.pow_mem_can hi hp hc hf hw (N := 10*n) (by omega)
  exact ⟨_,h,L,U,rfl⟩

/-- Descent on the length of the primitive word. At each step, the
smaller tenth power occurs literally in the same canonical word W. -/
theorem root_or_mark (hn : 1 ≤ n) (hi : (i : ℕ∞) ≤ R) (hw : W ∈ T.Can i)
    (hp : Primitive V) (hf : Fresh T i V) (hin : (List.replicate 10 V).flatten <:+: W) :
    Root T i V ∨ ∃ b, Root T i b ∧ CycContains V (List.replicate 10 b).flatten := by
  suffices aux : ∀ d, ∀ v : Wd m, v.length ≤ d → Primitive v → Fresh T i v →
      (List.replicate 10 v).flatten <:+: W →
      Root T i v ∨ ∃ b, Root T i b ∧ CycContains v (List.replicate 10 b).flatten from
    aux V.length V le_rfl hp hf hin
  intro d
  induction d with
  | zero =>
    intro v hv hprim
    have := hprim.length_pos
    omega
  | succ d ih =>
    intro v hv hprim hfresh hvw
    by_cases hr : Resolved T i v
    · exact .inl (root_of_resolved hn hi hprim hfresh hw hvw hr)
    unfold Resolved at hr
    push Not at hr
    obtain ⟨b,hb,hcy,hno⟩ := hr
    have hlen := hcy.length_le
    rw [length_flatten_replicate] at hlen
    have hpos := hb.length_pos
    have hbw := hcy.infix_double.trans ((square v).trans hvw)
    rcases ih b (by omega) hb (fresh_of_positive hn hb hno) hbw with h | ⟨u,hu,huv⟩
    · exact .inr ⟨b,h,hcy⟩
    · exact .inr ⟨u,hu,cycContains_trans (by decide : 2 ≤ 10) hcy huv⟩

/-- Lemma rk:mark. Hypotheses hf and hnext separately exclude all old
lists and the new list. The conclusion gives a new root, including
when the old rank is one. -/
theorem mark (hn : 1 ≤ n) (hi : (i : ℕ∞) ≤ R) (hp : Primitive V)
    (hf : Fresh T i V) (hnext : (List.replicate n V).flatten ∉ nextRel T i)
    (hw : W ∈ T.Can i) (hin : (List.replicate 10 V).flatten <:+: W) :
    ∃ b, Root T i b ∧ CycContains V (List.replicate 10 b).flatten := by
  exact (root_or_mark hn hi hw hp hf hin).resolve_left
    (fun h => hnext ((root_iff hn).mpr h))

theorem Root.excludes (hx : Root T i x) (hy : Root T i y) :
    ¬ CycContains y (List.replicate 10 x).flatten := by
  intro h
  obtain ⟨j,_,hj,hm⟩ := hy.resolved x hx.prim h
  exact hx.fresh _ hj hm

/-- A root survives cyclic phase changes at rank i+1. -/
theorem Root.rotate (h : Root T i a) (hn : 1 ≤ n) (hi : (i : ℕ∞) ≤ R) (k : ℕ) :
    Root T i (a.rotate k) := by
  have hp := h.prim.length_pos
  refine ⟨L515.primitive_rotate h.prim k, S41.cycRed_rotate h.red k, ?_, ?_, ?_⟩
  · intro j hj hm
    have hrot : List.IsRotated (a.rotate k) a := List.IsRotated.symm ⟨k,rfl⟩
    obtain ⟨u,hu⟩ := hrot
    have hh := T.ih3_shift j (rk_mono hj hi) _ hm u
    rw [L515.pow_rotate (by simpa using hp : 0 < (a.rotate k).length), hu] at hh
    exact h.fresh _ hj hh
  · obtain ⟨_,hw,L,U,rfl⟩ := h.short hn
    have hbig := T.pow_mem_can hi h.prim h.red h.fresh hw
      (N := 10*n+10*n) (by omega)
    have hcopy := S41.rotate_infix_double (List.replicate (10*n) a).flatten k
    rw [← flatten_replicate_add, L515.pow_rotate hp] at hcopy
    exact ⟨_,hbig,hcopy.trans ⟨L,U,rfl⟩⟩
  · exact fun b hb hcy => h.resolved b hb (cycContains_rotate hcy)

theorem Root.inverse (h : Root T i a) (hi : (i : ℕ∞) ≤ R) :
    Root T i (FreeGroup.invRev a) := by
  refine ⟨S41.primitive_invRev h.prim, S41.cycRed_invRev h.red, ?_, ?_, ?_⟩
  · intro j hj hm
    have h' := T.ih3_inv j (rk_mono hj hi) _ hm
    rw [S41.invRev_pow, FreeGroup.invRev_invRev] at h'
    exact h.fresh _ hj h'
  · obtain ⟨U,hu,hin⟩ := h.long
    refine ⟨_,T.invRev_mem_can hi hu,?_⟩
    rw [← S41.invRev_pow]
    exact S41.infix_invRev hin
  · intro b hb hc
    have h' := cycContains_invRev hc
    rw [FreeGroup.invRev_invRev, S41.invRev_pow] at h'
    obtain ⟨j,hj,hji,hm⟩ := h.resolved _ (S41.primitive_invRev hb) h'
    have h'' := T.ih3_inv j (rk_mono hji hi) _ hm
    rw [S41.invRev_pow, FreeGroup.invRev_invRev] at h''
    exact ⟨j,hj,hji,h''⟩

/-- IH 3 for any underlying tower whose newly specified list agrees with
the selection, independently of how its new canonical map is chosen. -/
theorem next_ih3 {R' : ℕ∞} (U : Tower m n 10 0 R') (hn : 1 ≤ n) (hi : (i : ℕ∞) ≤ R)
    (hold : ∀ j, j ≤ i → U.Rel j = T.Rel j) (hnew : U.Rel (i+1) = nextRel T i) :
    U.IH3At (i+1) := by
  unfold Tower.IH3At
  rw [hnew]
  refine ⟨?_,?_,?_,?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact ⟨a,ha.prim,ha.red,rfl⟩
  · rintro _ ⟨a,ha,rfl⟩ k
    exact ⟨_,ha.rotate hn hi k,L515.pow_rotate ha.prim.length_pos n k⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact ⟨_,ha.inverse hi,S41.invRev_pow a n⟩
  · intro j hj
    rw [hold _ (by omega)]
    apply Set.disjoint_left.mpr
    rintro _ hw ⟨a,ha,rfl⟩
    exact ha.fresh j (by omega) hw

/-- Same-rank part of IH 5, with a sharper bound on the shorter
period. The shorter root cannot occur ten times in one rotation
of the longer root. -/
theorem same_overlap (hx : Root T i x) (hy : Root T i y) (hne : x ≠ y)
    (hle : x.length ≤ y.length) {N M : ℕ}
    (hcx : c <+: (List.replicate N x).flatten)
    (hcy : c <+: (List.replicate M y).flatten) :
    c.length < min (11*x.length) (2*y.length) ∧
    c.length < x.length+y.length - Nat.gcd x.length y.length := by
  have hnc : x ++ y ≠ y ++ x := fun h => hne (S41.primitive_comm_eq hx.prim hy.prim h)
  have hs := lemma_4_9_list' hnc hcx hcy
  have hc : c.length < 11*x.length := by
    by_contra bad
    have hp := hx.prim.length_pos
    have hcl := hcx.length_le
    rw [length_flatten_replicate] at hcl
    have hN : 10 ≤ N := by
      by_contra hn
      have := Nat.mul_le_mul_right x.length (show N ≤ 9 by omega)
      omega
    have hpre : (List.replicate 10 x).flatten <+: c :=
      List.prefix_of_prefix_length_le (S41.pow_prefix_pow x hN) hcx
        (by rw [length_flatten_replicate]; omega)
    have hfrac : FracPower y (List.replicate 10 x).flatten :=
      ⟨M,(hpre.trans hcy).isInfix⟩
    obtain ⟨q,hq⟩ := S41.fracPower_cycle hfrac (by rw [length_flatten_replicate]; omega)
    exact hx.excludes hy ⟨q,hq.isInfix⟩
  exact ⟨by omega,hs⟩

/-- Uniform selection for old ranks. Rank one contains just letter
powers. No stricter exclusion is imposed at rank two. -/
structure UpTo (T : TowerFull m n 10 0 R) (i : ℕ) : Prop where
  letters : 1 ≤ i → T.toTower.RelSpecAt 1
  later : ∀ k, 1 ≤ k → k+1 ≤ i → T.Rel (k+1) = nextRel T k

/-- IH 5 for an old and a new root. This proof uses the rule at the
old rank directly, without requiring earlier cycles to be complete. -/
theorem cross_overlap (hn : 1 ≤ n) (hi : (i : ℕ∞) ≤ R) (hold : UpTo T i)
    {j : ℕ} (hj : 1 ≤ j) (hji : j ≤ i)
    (hx : (List.replicate n x).flatten ∈ T.Rel j) (hy : Root T i y)
    (hcx : c <+: (List.replicate n x).flatten)
    (hcy : c <+: (List.replicate n y).flatten) :
    c.length < 2*y.length := by
  have hxpr : Primitive x := T.toTower.root_primitive
    (T.toTower.ih3At hj (rk_mono hji hi)) hn hx
  have hne : x ≠ y := by
    rintro rfl
    exact hy.fresh j hji hx
  have hnc : x ++ y ≠ y ++ x := fun h => hne (S41.primitive_comm_eq hxpr hy.prim h)
  have hbound := lemma_4_9_list' hnc hcx hcy
  by_contra bad
  have hlt : y.length < x.length := by omega
  have hp := hy.prim.length_pos
  have hn2 : 2 ≤ n := by
    have hcl := hcy.length_le
    rw [length_flatten_replicate] at hcl
    by_contra hs
    have h1 : n = 1 := by omega
    rw [h1] at hcl
    omega
  have hpre := S41.pow_prefix_pow y hn2
  rw [S41.pow_two] at hpre
  have hyy : y ++ y <+: (List.replicate n x).flatten :=
    (List.prefix_of_prefix_length_le hpre hcy
      (by rw [List.length_append]; omega)).trans hcx
  by_cases h1 : j = 1
  · subst j
    rw [(hold.letters hji).1 rfl] at hx
    obtain ⟨u,hu,_,hl⟩ := hx
    rw [TowerGlue.flatten_replicate_inj hn hu] at hlt
    omega
  obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
  rw [hold.later k (by omega) hji, root_iff hn] at hx
  have hres : Resolved T k y := by
    intro a ha hcyc
    have hlen := hcyc.length_le
    have hfrac : FracPower x (List.replicate 10 a).flatten :=
      ⟨n,hcyc.infix_double.trans hyy.isInfix⟩
    obtain ⟨q,hq⟩ := S41.fracPower_cycle hfrac (by omega)
    exact hx.resolved a ha ⟨q,hq.isInfix⟩
  have hyk : Root T k y := by
    obtain ⟨U,hU,hin⟩ := hy.long
    exact ⟨hy.prim,hy.red,fun t ht => hy.fresh t (by omega),
      ⟨U,T.toTower.can_mono_mem (by omega) hi hU,hin⟩,hres⟩
  apply hy.fresh (k+1) hji
  rw [hold.later k (by omega) hji]
  exact (root_iff hn).mpr hyk

/-- Reformulation using Cycl, useful for the limit argument. For old
rank i ≥ 1 the uniform rule is the old rank ≥ 3 clause used verbatim,
including when the new rank is 2. -/
theorem root_iff_cycl (hn : 1 ≤ n) (hi : (i : ℕ∞) ≤ R) (hi1 : 1 ≤ i) :
    Root T i a ↔
      (List.replicate n a).flatten ∈ T.toTower.Cycl i ∧ Primitive a ∧
      (∀ b : Wd m, CycRed b → Primitive b → CycContains a (List.replicate 10 b).flatten →
        ∃ j, 1 ≤ j ∧ j ≤ i ∧ (List.replicate n b).flatten ∈ T.Rel j) := by
  obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
  constructor
  · intro h
    refine ⟨?_,h.prim,fun b _ hb hc => h.resolved b hb hc⟩
    refine ⟨S41.cycRed_pow h.red n,?_,a,n,hn,h.prim,rfl,h.fresh⟩
    rw [S41.pow_mul]
    exact h.long
  · rintro ⟨hcy,hp,hr⟩
    have hred : CycRed a := S41.cycRed_of_pow hn (T.toTower.cycl_cycRed hcy)
    have hf : Fresh T (k+1) a :=
      fun j hj => T.toTower.cycl_not_rel hn hi hcy hj
    refine ⟨hp,hred,hf,?_,?_⟩
    · have hlong := hcy.2.1
      rw [S41.pow_mul] at hlong
      exact hlong
    · intro b hb hcb
      have hredb : CycRed b :=
        FreeGroup.IsReduced.infix hred ((square b).trans hcb.infix_double)
      exact hr b hredb hb hcb

theorem UpTo.compatible (hn : 1 ≤ n) (hi : (i : ℕ∞) ≤ R) (h : UpTo T i)
    {r : ℕ} (hr : r ≤ i) (hne : r ≠ 2) : T.toTower.RelSpecAt r := by
  by_cases h1 : r = 1
  · subst r
    exact h.letters hr
  refine ⟨fun he => (h1 he).elim, fun he => (hne he).elim, ?_⟩
  intro h3
  obtain ⟨k,rfl⟩ : ∃ k, r = k+1 := ⟨r-1,by omega⟩
  rw [h.later k (by omega) hr, Nat.add_sub_cancel]
  ext w
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a,rfl,(root_iff_cycl hn (rk_mono (by omega : k ≤ i) hi)
      (by omega : 1 ≤ k)).mp ha⟩
  · rintro ⟨a,rfl,hrest⟩
    exact ⟨a,(root_iff_cycl hn (rk_mono (by omega : k ≤ i) hi)
      (by omega : 1 ≤ k)).mpr hrest,rfl⟩

/-- The old-rank rule depends only on Can i and the lists through i. -/
theorem next_congr {R' : ℕ∞} {U : TowerFull m n 10 0 R'}
    (hcan : U.Can i = T.Can i) (hrel : ∀ j, j ≤ i → U.Rel j = T.Rel j) :
    nextRel U i = nextRel T i := by
  have eq : ∀ a : Wd m, Root U i a ↔ Root T i a := by
    intro a
    constructor
    · intro ha
      refine ⟨ha.prim,ha.red,?_,by rw [← hcan]; exact ha.long,?_⟩
      · intro j hj
        rw [← hrel j hj]
        exact ha.fresh j hj
      · intro b hb hc
        obtain ⟨j,h1,hj,hm⟩ := ha.resolved b hb hc
        exact ⟨j,h1,hj,by rw [← hrel j hj]; exact hm⟩
    · intro ha
      refine ⟨ha.prim,ha.red,?_,by rw [hcan]; exact ha.long,?_⟩
      · intro j hj
        rw [hrel j hj]
        exact ha.fresh j hj
      · intro b hb hc
        obtain ⟨j,h1,hj,hm⟩ := ha.resolved b hb hc
        exact ⟨j,h1,hj,by rw [hrel j hj]; exact hm⟩
  ext w
  constructor
  · rintro ⟨a,h,he⟩
    exact ⟨a,(eq a).mp h,he⟩
  · rintro ⟨a,h,he⟩
    exact ⟨a,(eq a).mpr h,he⟩

theorem UpTo.step {R' : ℕ∞} {U : TowerFull m n 10 0 R'} (h : UpTo T i)
    (hi1 : 1 ≤ i) (hcan : ∀ j, j ≤ i → U.Can j = T.Can j)
    (hrel : ∀ j, j ≤ i → U.Rel j = T.Rel j)
    (hnext : U.Rel (i+1) = nextRel T i) : UpTo U (i+1) := by
  constructor
  · intro _
    refine ⟨fun _ => ?_,fun h => absurd h (by omega),fun h => absurd h (by omega)⟩
    rw [hrel 1 hi1,(h.letters hi1).1 rfl]
    rfl
  · intro k hk hki
    rw [next_congr (hcan k (by omega)) (fun j hj => hrel j (by omega))]
    by_cases he : k = i
    · subst k
      exact hnext
    · rw [hrel _ (by omega),h.later k hk (by omega)]

/-- Complete new-rank branch of TowerFull.ih5. -/
theorem next_ih5 {R' : ℕ∞} (U : Tower m n 10 0 R') (hn : 1 ≤ n) (hi : (i : ℕ∞) ≤ R)
    (h : UpTo T i) (hrel : ∀ j, j ≤ i → U.Rel j = T.Rel j)
    (hnext : U.Rel (i+1) = nextRel T i) (j : ℕ) (x y c : Wd m)
    (hj : 1 ≤ j) (hji : j ≤ i+1)
    (hx : (List.replicate n x).flatten ∈ U.Rel j)
    (hy : (List.replicate n y).flatten ∈ U.Rel (i+1))
    (hcx : c <+: (List.replicate n x).flatten)
    (hcy : c <+: (List.replicate n y).flatten) :
    (j < i+1 → c.length < 2*y.length) ∧
    (j = i+1 → x ≠ y → x.length ≤ y.length →
        c.length < min ((10+1)*x.length) (2*y.length)) := by
  rw [hnext,root_iff hn] at hy
  constructor
  · intro hlt
    rw [hrel _ (by omega)] at hx
    exact cross_overlap hn hi h hj (by omega) hx hy hcx hcy
  · rintro rfl hne hle
    rw [hnext,root_iff hn] at hx
    exact (same_overlap hx hy hne hle hcx hcy).1

/-- A discrete refinement for actual words. If p ≥ 3 the overlap is
at most 11p−3, without supposing that the periods are comparable. -/
theorem same_overlap_letters (hx : Root T i x) (hy : Root T i y) (hne : x ≠ y)
    (hle : x.length ≤ y.length) {N M : ℕ}
    (hcx : c <+: (List.replicate N x).flatten)
    (hcy : c <+: (List.replicate M y).flatten) :
    c.length+min 2 (x.length-1) < 11*x.length := by
  have hp := hx.prim.length_pos
  have hsum := (same_overlap hx hy hne hle hcx hcy).2
  have hg := Nat.gcd_pos_of_pos_left y.length hp
  by_cases hq : y.length < 10*x.length
  · omega
  by_contra bad
  have hcl := hcx.length_le
  rw [length_flatten_replicate] at hcl
  have hN : 10 ≤ N := by
    by_contra hn
    have := Nat.mul_le_mul_right x.length (show N ≤ 9 by omega)
    omega
  have hpre : (List.replicate 10 x).flatten <+: c :=
    List.prefix_of_prefix_length_le (S41.pow_prefix_pow x hN) hcx
      (by rw [length_flatten_replicate]; omega)
  have hfrac : FracPower y (List.replicate 10 x).flatten :=
    ⟨M,(hpre.trans hcy).isInfix⟩
  obtain ⟨q,hq⟩ := S41.fracPower_cycle hfrac (by rw [length_flatten_replicate]; omega)
  exact hx.excludes hy ⟨q,hq.isInfix⟩

/-- The remaining root-exclusion input to Windows.rootsAt. -/
theorem next_indep {R' : ℕ∞} (U : Tower m n 10 0 R') (hn : 1 ≤ n)
    (hnew : U.Rel (i+1) = nextRel T i) :
    ∀ b ∈ (U.ctxS (i+1) 10).Root, Sec72.Free (U.ctxS (i+1) 10).Root 10 b := by
  intro y hy x hx hin
  change (List.replicate n x).flatten ∈ U.Rel (i+1) at hx
  change (List.replicate n y).flatten ∈ U.Rel (i+1) at hy
  rw [hnew, root_iff hn] at hx hy
  exact hx.excludes hy ⟨0,by rw [List.rotate_zero]; exact hin⟩

/-- Corollary geo:two for any fractional reading, not just prefixes
of the unrotated roots. -/
theorem geo_two (hn : 1 ≤ n) (hi : (i : ℕ∞) ≤ R) (hp : Primitive V)
    (hf : Fresh T i V) (hnext : (List.replicate n V).flatten ∉ nextRel T i)
    (hw : W ∈ T.Can i) (hin : (List.replicate 10 V).flatten <:+: W)
    (hy : Root T i y) {U : Wd m} (hv : FracPower V U) (hu : FracPower y U) :
    U.length < V.length+y.length ∧ U.length < 2*V.length := by
  obtain ⟨r,N,hvr⟩ := S44b.frac_prefix_rot hp.length_pos hv
  obtain ⟨t,M,hyt⟩ := S44b.frac_prefix_rot hy.prim.length_pos hu
  have hrot := hy.rotate hn hi t
  have hback : List.IsRotated (V.rotate r) V := List.IsRotated.symm ⟨r,rfl⟩
  obtain ⟨u,he⟩ := hback
  have hne : V.rotate r ≠ y.rotate t := by
    intro eq
    rw [← eq] at hrot
    have h := hrot.rotate hn hi u
    rw [he] at h
    exact hnext ((root_iff hn).mpr h)
  have hnc : V.rotate r ++ y.rotate t ≠ y.rotate t ++ V.rotate r :=
    fun h => hne (S41.primitive_comm_eq (L515.primitive_rotate hp r) hrot.prim h)
  have hsum := lemma_4_9_list' hnc hvr hyt
  rw [List.length_rotate,List.length_rotate] at hsum
  refine ⟨by omega,?_⟩
  by_contra bad
  obtain ⟨z,hz,hzv⟩ := mark hn hi hp hf hnext hw hin
  have hzrot : CycContains (V.rotate r) (List.replicate 10 z).flatten := by
    have hc : CycContains ((V.rotate r).rotate u) (List.replicate 10 z).flatten :=
      by rw [he]; exact hzv
    exact cycContains_rotate hc
  have hpre : V.rotate r ++ V.rotate r <+: U := by
    have hpre := S44b.prefix_pow_comparable
      (List.prefix_refl (List.replicate 2 (V.rotate r)).flatten) hvr
      (by rw [length_flatten_replicate,List.length_rotate]; omega)
    rw [S41.pow_two] at hpre
    exact hpre
  have hfz : FracPower (y.rotate t) (List.replicate 10 z).flatten :=
    ⟨M,hzrot.infix_double.trans (hpre.trans hyt).isInfix⟩
  obtain ⟨q,hq⟩ := S41.fracPower_cycle hfz (by
    have := hzv.length_le
    rw [List.length_rotate]; omega)
  exact hz.excludes hrot ⟨q,hq.isInfix⟩

end Burnside253.Selection
end

-- Burnside253/ChooseRotate
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Disjointness of the two cyclic orientations for choosing priorities. -/
namespace Burnside253
open BurnsideOdd

theorem Paths.Hub.rotate_ne_invRev {m : ℕ} {a : Wd m}
    (ha : Primitive a) (red : CycRed a) (i j : ℕ) :
    a.rotate i ≠ FreeGroup.invRev (a.rotate j) := by
  intro eq
  have adj : L515.CycRed TowerGlue.linv (a.rotate j) := by
    rintro k x y hx hy rfl
    exact S72.not_reduced_adj hx hy (S41.cycRed_rotate red j)
  have pos := (L515.primitive_rotate ha j).length_pos
  apply L515.not_winv_infix_pow TowerGlue.linv TowerGlue.linv_ne pos
    (L515.PwRed.of_cycRed adj) 2
  rw [TowerGlue.winv_linv,← eq,S41.pow_two]
  obtain ⟨u,h⟩ := (show List.IsRotated a (a.rotate j) from ⟨j,rfl⟩).symm.trans
    (show List.IsRotated a (a.rotate i) from ⟨i,rfl⟩)
  rw [← h]
  exact S41.rotate_infix_double _ _

theorem Selection.Root.length_ge_two {m n k : ℕ} {R : ℕ∞} {T : TowerFull m n 10 0 R}
    {a : Wd m} (ha : Selection.Root T k a) (hs : Selection.UpTo T k) (hk : 0 < k) :
    2 ≤ a.length := by
  by_contra! lt
  have pos := ha.prim.length_pos
  apply ha.fresh 1 hk
  rw [(hs.letters hk).1 rfl]
  exact ⟨a,rfl,S41.cycRed_pow ha.red n,by omega⟩

end Burnside253
end

-- Burnside253/Powers
section
-- Ported from Burnside367, changed Dec 2026. GPL-3.0-only. See CHANGES.md.

namespace Burnside253
open BurnsideOdd BurnsideOdd.S72c
variable {m n : ℕ} {R : ℕ∞}

/-- Extract a primitive root. Its powers are prefixes of powers of the given word. -/
theorem bounded_root (T : Tower m n 10 0 R) {i κ : ℕ} {a : Wd m}
    (hc : a ∈ T.Cycl i) (ha : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (hb : ∀ N, Bounded T (i+1) κ (List.replicate N a).flatten) :
    ∃ (ρ : Wd m) (k : ℕ), Primitive ρ ∧ 1 ≤ k ∧ a = (List.replicate k ρ).flatten ∧
      FreeGroup.mk ρ ^ n ∉ relN T.Rel (i+1) ∧
      (∃ W ∈ T.Can i, (List.replicate 10 ρ).flatten <:+: W) ∧
      ∀ N, Bounded T (i+1) κ (List.replicate N ρ).flatten := by
  obtain ⟨ρ, k, hρ, hk, hkρ⟩ := S41.exists_primitive_root _ a le_rfl (ne_nil_of_pow_not_mem ha)
  have hp (N : ℕ) : (List.replicate N ρ).flatten <:+: (List.replicate N a).flatten := by
    rw [hkρ, S41.pow_mul]
    exact (TowerFull.pow_prefix_le (Nat.le_mul_of_pos_right _ hk)).isInfix
  obtain ⟨L, U, hw⟩ := cycl_witness T hc
  refine ⟨ρ, k, hρ, hk, hkρ, ?_, ⟨_, hw, (hp 10).trans ⟨L, U, rfl⟩⟩, ?_⟩
  · intro h
    apply ha
    rw [hkρ, Tower.mk_flatten_replicate, ← pow_mul, Nat.mul_comm k n, pow_mul]
    exact Subgroup.pow_mem _ h k
  · exact fun N => bounded_infix (hb N) (hp N)

/-- Reindex an eventual canonical form along the multiples of any positive k.
The extra copies before the new starting index are absorbed into the left end. -/
theorem shape_along_multiples (f : Wd m → Wd m) {a Y L U : Wd m} {b M₀ : ℕ}
    (hb : b ≤ M₀)
    (shape : ∀ M, M₀ ≤ M → f (List.replicate M a).flatten =
      L ++ (List.replicate (M-b) Y).flatten ++ U)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ L' : Wd m, ∀ K, M₀ ≤ K →
      f (List.replicate K (List.replicate k a).flatten).flatten =
        L' ++ (List.replicate (K-M₀) (List.replicate k Y).flatten).flatten ++ U := by
  refine ⟨L ++ (List.replicate (M₀*k-b) Y).flatten, ?_⟩
  intro K hK
  have e : K*k - b = (M₀*k-b) + (K-M₀)*k := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right k hK
    have := Nat.le_mul_of_pos_right M₀ hk
    omega
  rw [S41.pow_mul, S41.pow_mul, shape _ (hK.trans (Nat.le_mul_of_pos_right _ hk)),
    e, flatten_replicate_add]
  simp only [List.append_assoc]

/-- Pure powers, with an upper bound of κ + 10 after the two end repairs. -/
theorem controlled_ends (T : Tower m n 10 0 R) (h7 : T.H7) (h11 : T.H11)
    (h12 : T.H12 0) {i : ℕ} (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) {ρ : Wd m}
    (hρ : Primitive ρ) (hne : FreeGroup.mk ρ ^ n ∉ relN T.Rel (i+1))
    (hwit : ∃ W ∈ T.Can i, (List.replicate 10 ρ).flatten <:+: W)
    {κ : ℕ} (hκ : 32 ≤ κ)
    (hbd : ∀ N, Bounded T (i+1) κ (List.replicate N ρ).flatten) :
    ∃ L U : Wd m, ∀ N, 10 ≤ N →
      T.can i (List.replicate (N+20) ρ).flatten = L ++ (List.replicate N ρ).flatten ++ U ∧
      L ++ (List.replicate N ρ).flatten ++ U ∈ T.Can i ∧
      Bounded T (i+1) (κ+10) (L ++ (List.replicate N ρ).flatten ++ U) := by
  obtain ⟨W, hW, hw⟩ := hwit
  have hred : FreeGroup.IsReduced (ρ ++ ρ) := by
    apply (T.mem_can_isReduced (rk_pred hi) hW).infix
    rw [← S41.pow_two]
    exact (TowerFull.pow_prefix_le (by decide : 2 ≤ 10)).isInfix.trans hw
  have hrel (l : ℕ) (hl : l ≤ i+1) : (List.replicate n ρ).flatten ∉ T.Rel l := by
    intro h
    apply hne
    rw [← Tower.mk_flatten_replicate]
    exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨l, hl, h⟩)
  obtain ⟨L, U, hLU⟩ := hw
  rw [← hLU] at hW
  obtain ⟨E, V, P, D, fE, fD, hV, hP, hmid, hcan⟩ :=
    pow_form T h7 h11 h12 hi hρ hred hrel hW
  have h3 := T.ih3At (by omega : 1 ≤ i+1) hi
  refine ⟨E ++ V, P ++ D, ?_⟩
  intro N hN
  obtain ⟨e, h⟩ := hcan N hN
  refine ⟨e, h, ?_⟩
  simpa only [List.append_assoc] using
    bounded_mid T h3 (ne_nil_of_pow_not_mem hne) hne
      fE fD hV hP (hmid N) (hbd _) hκ (by omega)

/-- §13.1. Persist the same literal period at the next rank, including the
case in which that period is itself a proper power. -/
theorem fixed_period (T : Tower m n 10 0 R) {κ : ℕ} (hκ : 32 ≤ κ) (hn : 2*κ+124 ≤ n) (h7 : T.H7) (h11 : T.H11)
    (h12 : T.H12 0) {i : ℕ} (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) {a : Wd m}
    (hc : a ∈ T.Cycl i) (ha : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (hb : ∀ N, Bounded T (i+1) κ (List.replicate N a).flatten) :
    ∃ (γ : ℕ) (Lw Rw : Wd m), ∀ K, γ ≤ K →
      T.can (i+1) (List.replicate K a).flatten =
        Lw ++ (List.replicate (K-γ) a).flatten ++ Rw := by
  obtain ⟨ρ, k, hρ, hk, hkρ, hne, hwit, hbd⟩ := bounded_root T hc ha hb
  obtain ⟨L, U, hcan⟩ := controlled_ends T h7 h11 h12 hi hρ hne hwit hκ hbd
  have shape (M : ℕ) (hM : 30 ≤ M) :
      T.can (i+1) (List.replicate M ρ).flatten =
        L ++ (List.replicate (M-20) ρ).flatten ++ U := by
    obtain ⟨e, h, hbound⟩ := hcan (M-20) (by omega)
    rw [show M-20+20 = M by omega] at e
    rw [T.can_succ i hi, e]
    apply T.ih6 (i+1) hi
    apply T.ih4 i hi _ h
    intro b u hbr hu hin
    have hl := hbound b u hbr hu hin
    have hmul := Nat.mul_le_mul_right b.length hn
    rw [Nat.add_mul,Nat.mul_assoc] at hmul
    rw [Nat.add_mul] at hl
    omega
  obtain ⟨L', he⟩ := shape_along_multiples (T.can (i+1)) (by decide : 20 ≤ 30) shape hk
  rw [hkρ]
  exact ⟨30, L', U, he⟩

theorem fixed_period53 (T : Tower m n 10 0 R) (hn : 230 ≤ n) (h7 : T.H7) (h11 : T.H11)
    (h12 : T.H12 0) {i : ℕ} (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) {a : Wd m}
    (hc : a ∈ T.Cycl i) (ha : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (hb : ∀ N, Bounded T (i+1) 53 (List.replicate N a).flatten) :
    ∃ (γ : ℕ) (Lw Rw : Wd m), ∀ K, γ ≤ K →
      T.can (i+1) (List.replicate K a).flatten =
        Lw ++ (List.replicate (K-γ) a).flatten ++ Rw :=
  fixed_period T (by decide : 32 ≤ 53) hn h7 h11 h12 hi hc ha hb

end Burnside253
end

-- Burnside253/Rotation
section
-- Ported from Burnside367, changed Dec 2026. GPL-3.0-only. See CHANGES.md.

namespace Burnside253
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c
variable {m n : ℕ} {R : ℕ∞} {i : ℕ}
variable (T : Tower m n 10 0 R)
variable (h3 : T.IH3At (i+1))
/- A long segment in powers of an unlisted period gives a whole number of
periods inside one rotation. The extra period accounts for the wrap. -/
include h3 in
theorem large_rotation {A a U : Wd m} {k N : ℕ}
    (hn : FreeGroup.mk A ^ n ∉ relN T.Rel (i+1)) (ha : a ∈ Rt T (i+1))
    (hf : FracPower a U) (hu : U <:+: (List.replicate N A).flatten)
    (hl : (k+1)*a.length < U.length) :
    ∃ q b, b ∈ Rt T (i+1) ∧ (List.replicate k b).flatten <+: A.rotate q := by
  have p := rt_prim T h3 _ ha
  have len : U.length < A.length + a.length := by
    by_contra! h
    obtain ⟨c,s,e⟩ := fw_power p (ne_nil_of_pow_not_mem hn) hf hu h
    apply hn
    rw [e]
    exact pow_mem_of_root le_rfl (rt_rot T h3 _ ha c)
  rw [Nat.add_mul, one_mul] at hl
  obtain ⟨j,hj⟩ := S44.rot_pow_prefix p.length_pos hf (k := k) (by omega)
  obtain ⟨q,hq⟩ := Sec72.prefix_rotate_of_infix_pow (hj.isInfix.trans hu)
    (by rw [length_flatten_replicate, List.length_rotate]; omega)
  exact ⟨q,_,rt_rot T h3 _ ha j,hq⟩

end Burnside253
end

-- Burnside253/Subword
section
-- Ported from Burnside367, changed Dec 2026. GPL-3.0-only. See CHANGES.md.


/-!
# Canonicalizing a subword, §12.2 (17.D)

Adapted for the integer potential from M. Matveeva, BurnsideOdd/Section72l.lean,
`cancel_common'` and `can_sub_split`, commit 45336ab361e6a1723b88e46ee911ce49f8bb3781.
GPL-3.0-only. The equalities for the words are kept, but the estimates use only
the two costs for a cut, monotonicity, and vanishing on words free of 20th powers.
No axiom about canonicalization at the next rank is assumed.
-/

namespace Burnside253

open BurnsideOdd BurnsideOdd.S72

variable {m n : ℕ} {R : ℕ∞}

/-- Across a single boundary, an occurrence of 20 full periods would
force 10 periods on at least one side, possibly with a rotated root. -/
theorem short_pair (T : Tower m n 10 0 R) {i : ℕ} (h3 : T.IH3At (i + 1))
    {U V : Wd m} (hU : Sec72.Free (Rt T (i + 1)) 10 U)
    (hV : Sec72.Free (Rt T (i + 1)) 10 V) : Sec72.Free (Rt T (i + 1)) 20 (U ++ V) := by
  intro a ha h
  obtain ⟨x, y, e, hx, hy⟩ := infix_append_split h
  have hx' := Sec72.Free.bnd (rt_rot T h3) ha hU x hx
    ⟨20, [], y, by rw [e, List.nil_append]⟩
  have hy' := Sec72.Free.bnd (rt_rot T h3) ha hV y hy
    ⟨20, x, [], by rw [e, List.append_nil]⟩
  have l := congrArg List.length e
  rw [length_flatten_replicate, List.length_append] at l
  omega

private theorem cancel_common' {X₀ Y₀ W A' G₁ Z G₂ B' : Wd m}
    (hX : X₀ ++ FreeGroup.invRev W = A' ++ G₁ ++ Z)
    (hY : W ++ Y₀ = FreeGroup.invRev Z ++ G₂ ++ B')
    (hred : FreeGroup.reduce ((X₀ ++ FreeGroup.invRev W) ++ (W ++ Y₀)) =
      (A' ++ G₁) ++ (G₂ ++ B')) :
    A' ++ G₁ <+: X₀ ∧ G₂ ++ B' <:+ Y₀ := by
  have hmk : FreeGroup.mk ((X₀ ++ FreeGroup.invRev W) ++ (W ++ Y₀)) =
      FreeGroup.mk (X₀ ++ Y₀) := by
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  have hr : FreeGroup.reduce ((X₀ ++ FreeGroup.invRev W) ++ (W ++ Y₀)) =
      FreeGroup.reduce (X₀ ++ Y₀) := by
    rw [← FreeGroup.toWord_mk, hmk, FreeGroup.toWord_mk]
  have hle : (FreeGroup.reduce (X₀ ++ Y₀)).length ≤ (X₀ ++ Y₀).length :=
    (FreeGroup.Red.sublist FreeGroup.reduce.red).length_le
  rw [hr] at hred
  have l1 := congrArg List.length hred
  have l2 := congrArg List.length hX
  have l3 := congrArg List.length hY
  simp only [List.length_append, FreeGroup.invRev_length] at l1 l2 l3 hle
  have hWZ : W.length ≤ Z.length := by omega
  have hs1 : FreeGroup.invRev W <:+ A' ++ G₁ ++ Z := by rw [← hX]; exact List.suffix_append _ _
  have hs2 : Z <:+ A' ++ G₁ ++ Z := List.suffix_append _ _
  have hs : FreeGroup.invRev W <:+ Z :=
    List.suffix_of_suffix_length_le hs1 hs2 (by rw [FreeGroup.invRev_length]; exact hWZ)
  obtain ⟨Z₀, hZ₀⟩ := hs
  constructor
  · refine ⟨Z₀, ?_⟩
    rw [← hZ₀, ← List.append_assoc] at hX
    exact (List.append_cancel_right hX).symm
  · refine ⟨FreeGroup.invRev Z₀, ?_⟩
    rw [← hZ₀, FreeGroup.invRev_append, FreeGroup.invRev_invRev] at hY
    simp only [List.append_assoc] at hY
    have := List.append_cancel_left hY
    exact this.symm

/-- The estimate for any infix, including a word wholly swallowed by
the input triangle. The latter case requires cancellation of a common
prefix and a decomposition into two pairs of short words. -/
theorem subword_bound (T : Tower m n 10 0 R) (h7 : T.H7) (h12 : T.H12 0) {i : ℕ}
    (hi : (i : ℕ∞) ≤ R) (h3 : T.IH3At (i + 1)) (φ : Wd m → ℕ)
    (mono : ∀ {U V : Wd m}, U <:+: V → φ U ≤ φ V)
    (pair : ∀ {E F}, Sec72.Free (Rt T (i+1)) 20 E → Sec72.Free (Rt T (i+1)) 20 F →
      φ (E ++ F) ≤ 20)
    (left : ∀ {U V}, Sec72.Free (Rt T (i + 1)) 10 U → φ (U ++ V) ≤ φ V + 10)
    (right : ∀ {U V}, Sec72.Free (Rt T (i + 1)) 10 V → φ (U ++ V) ≤ φ U + 10)
    (zero20 : ∀ {U}, Sec72.Free (Rt T (i + 1)) 20 U → φ U = 0)
    {A U : Wd m} (hA : A ∈ T.Can i) (hin : U <:+: A) : φ (T.can i U) ≤ φ U + 20 := by
  obtain ⟨L, Rr, he'⟩ := hin
  have he := he'.symm
  have hS : T.SideFree i := T.sideFree_zero i h3
  have sh : ∀ {D : Wd m}, T.Free i D → Sec72.Free (Rt T (i + 1)) 10 D :=
    fun hD => (tfree_iff T i _).mp hD
  have pairs : ∀ {E F : Wd m}, Sec72.Free (Rt T (i + 1)) 20 E →
      Sec72.Free (Rt T (i + 1)) 20 F → φ (E ++ F) ≤ φ U + 20 := by
    intro E F hE hF
    have b := pair hE hF
    omega
  obtain ⟨P₁, D₁, D₃, triD, e1, e2⟩ := h12 i hi A (L ++ U) hA ⟨Rr, he.symm⟩
  obtain ⟨fD₁, -, fD₃⟩ := hS D₁ [] D₃ triD
  rcases List.append_eq_append_iff.mp e1 with ⟨U₁, hP, hU'⟩ | ⟨c', hL, hD⟩
  ·
    have hmem : L ++ (U₁ ++ D₃) ∈ T.Can i := by
      have := T.can_mem i hi (L ++ U)
      rw [e2, hP, List.append_assoc] at this
      exact this
    obtain ⟨E₂, E₃, S'', triE, f1, f2⟩ := T.ih12_suffix h7 h12 (i := i)
      (by rw [Nat.add_zero]; exact hi) hmem (List.suffix_append _ _)
    obtain ⟨-, -, fE₃⟩ := hS [] E₂ E₃ triE
    have hc : T.can i U = T.can i (U₁ ++ D₃) := by
      apply (T.cls_eq_iff hi).mp
      have ht := T.triAt_cls triD
      rw [T.cls_nil, mul_one] at ht
      rw [hU', T.cls_append, T.cls_append, ht]
    rcases List.append_eq_append_iff.mp f1 with ⟨a', -, hD₃⟩ | ⟨c', hU₁, hV⟩
    · have hS' : Sec72.Free (Rt T (i + 1)) 10 S'' :=
        free_infix (sh fD₃) ⟨a', [], by rw [hD₃, List.append_nil]⟩
      rw [hc, f2, zero20 (short_pair T h3 (sh fE₃) hS')]
      exact Nat.zero_le _
    · have hc' : c' <:+: U := ⟨E₂, D₁, by rw [hU', hU₁]⟩
      have b₁ := left (V := c' ++ D₃) (sh fE₃)
      have b₂ := right (U := c') (sh fD₃)
      have b₃ := mono hc'
      rw [hc, f2, hV]
      omega
  ·
    obtain ⟨L₁, F₁, F₃, triF, g1, g2⟩ :=
      h12 i hi A L hA ⟨U ++ Rr, by rw [he, List.append_assoc]⟩
    obtain ⟨fF₁, -, fF₃⟩ := hS F₁ [] F₃ triF
    have hXm : FreeGroup.invRev (T.can i L) ∈ T.Can i :=
      T.invRev_mem_can h7 hi (T.can_mem i hi L)
    have hYm : T.can i (L ++ U) ∈ T.Can i := T.can_mem i hi _
    set d := T.dec i (FreeGroup.invRev (T.can i L)) (T.can i (L ++ U)) with hd
    obtain ⟨triG, hX', hY', hred, hcan⟩ := T.ih10 i hi _ _ hXm hYm
    obtain ⟨-, -, fG₃⟩ := hS _ _ _ triG
    have hc : T.can i U = T.can i (FreeGroup.invRev (T.can i L) ++ T.can i (L ++ U)) := by
      apply (T.cls_eq_iff hi).mp
      rw [T.cls_append, T.cls_invRev, T.cls_can hi, T.cls_can hi, T.cls_append]
      group
    have hL₁ : L₁ <+: L := ⟨F₁, g1.symm⟩
    have hP₁ : P₁ <+: L := ⟨c', hL.symm⟩
    rcases le_total L₁.length P₁.length with hl | hl
    · obtain ⟨Q, hQ⟩ := List.prefix_of_prefix_length_le hL₁ hP₁ hl
      have hF : F₁ = Q ++ c' := by
        have : L₁ ++ F₁ = L₁ ++ (Q ++ c') := by rw [← g1, hL, ← hQ, List.append_assoc]
        exact List.append_cancel_left this
      have sQ : Sec72.Free (Rt T (i + 1)) 10 Q :=
        free_infix (sh fF₁) ⟨[], c', by rw [hF, List.nil_append]⟩
      have hXe : FreeGroup.invRev (T.can i L) = FreeGroup.invRev F₃ ++ FreeGroup.invRev L₁ := by
        rw [g2, FreeGroup.invRev_append]
      have hYe : T.can i (L ++ U) = L₁ ++ (Q ++ D₃) := by rw [e2, ← hQ, List.append_assoc]
      obtain ⟨h1, h2⟩ := cancel_common' (X₀ := FreeGroup.invRev F₃) (W := L₁) (Y₀ := Q ++ D₃)
        (hXe.symm.trans hX') (hYe.symm.trans hY') (by rw [← hXe, ← hYe]; exact hred)
      have sA : Sec72.Free (Rt T (i + 1)) 10 d.A' :=
        free_infix (free_invRev (rt_inv T h3) (sh fF₃)) ((List.prefix_append _ _).trans h1).isInfix
      rw [hc, hcan]
      exact pairs (short_pair T h3 sA (sh fG₃))
        (free_infix (short_pair T h3 sQ (sh fD₃)) ((List.suffix_append _ _).trans h2).isInfix)
    · obtain ⟨Q', hQ'⟩ := List.prefix_of_prefix_length_le hP₁ hL₁ hl
      have hc' : c' = Q' ++ F₁ := by
        have : P₁ ++ c' = P₁ ++ (Q' ++ F₁) := by rw [← hL, g1, ← hQ', List.append_assoc]
        exact List.append_cancel_left this
      have sQ' : Sec72.Free (Rt T (i + 1)) 10 Q' :=
        free_infix (sh fD₁) ⟨[], F₁ ++ U, by rw [hD, hc']; simp⟩
      have hXe : FreeGroup.invRev (T.can i L) =
          (FreeGroup.invRev F₃ ++ FreeGroup.invRev Q') ++ FreeGroup.invRev P₁ := by
        rw [g2, ← hQ', FreeGroup.invRev_append, FreeGroup.invRev_append, List.append_assoc]
      have hYe : T.can i (L ++ U) = P₁ ++ D₃ := e2
      obtain ⟨h1, h2⟩ := cancel_common' (X₀ := FreeGroup.invRev F₃ ++ FreeGroup.invRev Q')
        (W := P₁) (Y₀ := D₃)
        (hXe.symm.trans hX') (hYe.symm.trans hY') (by rw [← hXe, ← hYe]; exact hred)
      have s2 := short_pair T h3 (free_invRev (rt_inv T h3) (sh fF₃))
        (free_invRev (rt_inv T h3) sQ')
      rw [hc, hcan, List.append_assoc]
      exact pairs (free_infix s2 ((List.prefix_append _ _).trans h1).isInfix)
        (short_pair T h3 (sh fG₃) (free_infix (sh fD₃) ((List.suffix_append _ _).trans h2).isInfix))

/-- (17.E) The product in the previous rank is a prefix, one short
output side, and a suffix. Only one cut has the full cost. -/
theorem product_bound (T : Tower m n 10 0 R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i + 1)) {c : ℕ} (φ : Wd m → ℕ)
    (mono : ∀ {U V : Wd m}, U <:+: V → φ U ≤ φ V)
    (cut : ∀ U V, φ (U ++ V) ≤ φ U + φ V + c)
    (right : ∀ {U V}, Sec72.Free (Rt T (i + 1)) 10 V → φ (U ++ V) ≤ φ U + 10)
    (X Y : Wd m) : φ (T.can i (X ++ Y)) ≤ φ (T.can i X) + φ (T.can i Y) + (c+10) := by
  obtain ⟨A, D₁, D₂, D₃, B, Z, tri, hX, hY, -, h⟩ :=
    T.ih10_exists hi (T.can_mem i hi X) (T.can_mem i hi Y)
  have hD₃ := (T.sideFree_zero i h3 _ _ _ tri).2.2
  have hA : A <:+: T.can i X := ⟨[], D₁ ++ Z, by rw [hX, List.nil_append, List.append_assoc]⟩
  have hB : B <:+: T.can i Y := ⟨FreeGroup.invRev Z ++ D₂, [], by rw [hY, List.append_nil]⟩
  have c₁ := mono hA
  have c₂ := mono hB
  have c₃ := right (U := A) ((tfree_iff T i D₃).mp hD₃)
  have c₄ := cut (A ++ D₃) B
  rw [T.can_append_can hi] at h
  rw [h]
  omega

/-- The power estimate of (17.E). At exponent zero nonnegative
superadditivity at the empty word forces its cost to be zero. -/
theorem power_bound (T : Tower m n 10 0 R) (hn : 110 ≤ n) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i + 1)) {c : ℕ} (φ : Wd m → ℕ)
    (mono : ∀ {U V : Wd m}, U <:+: V → φ U ≤ φ V)
    (cut : ∀ U V, φ (U ++ V) ≤ φ U + φ V + c)
    (right : ∀ {U V}, Sec72.Free (Rt T (i + 1)) 10 V → φ (U ++ V) ≤ φ U + 10)
    (add : ∀ X Y, φ X + φ Y ≤ φ (X ++ Y))
    (A : Wd m) (j : ℕ) :
    φ (T.can i (List.replicate j A).flatten) ≤ j * (φ (T.can i A) + (c+10)) := by
  induction j with
  | zero =>
    have z := add [] []
    rw [List.nil_append] at z
    rw [List.replicate_zero, List.flatten_nil, T.can_nil hn hi, Nat.zero_mul]
    omega
  | succ j ih =>
    have c := product_bound T hi h3 φ mono cut right (List.replicate j A).flatten A
    rw [Sec72.flatten_replicate_succ, Nat.succ_mul]
    omega

/-- A rotated word repeated j times fits in j+1 copies of the original. -/
theorem rotation_infix {α : Type*} (A : List α) (q j : ℕ) :
    (List.replicate j (A.rotate q)).flatten <:+: (List.replicate (j + 1) A).flatten := by
  rw [List.rotate_eq_drop_append_take_mod]
  refine ⟨A.take (q % A.length), A.drop (q % A.length), ?_⟩
  rw [← Sec72.pow_split, List.take_append_drop]

/-- (17.F) All rotations are controlled for *every* stabilized representation.
Choosing j = (γ + 1) times the upper slope, plus 1, avoids a real limit. -/
theorem period_bound (T : Tower m n 10 0 R) (hn : 110 ≤ n) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i + 1)) {c : ℕ} (φ : Wd m → ℕ)
    (mono : ∀ {U V : Wd m}, U <:+: V → φ U ≤ φ V)
    (cut : ∀ U V, φ (U ++ V) ≤ φ U + φ V + c)
    (right : ∀ {U V}, Sec72.Free (Rt T (i + 1)) 10 V → φ (U ++ V) ≤ φ U + 10)
    (add : ∀ X Y, φ X + φ Y ≤ φ (X ++ Y))
    {A Tw At S : Wd m} {γ : ℕ}
    (hcan : ∀ K, γ ≤ K → T.can i (List.replicate K A).flatten =
      Tw ++ (List.replicate (K - γ) At).flatten ++ S) :
    ∀ q, φ (At.rotate q) ≤ φ (T.can i A) + (c+10) := by
  intro q
  have lo : ∀ j : ℕ, j * φ (At.rotate q) ≤ φ (List.replicate j (At.rotate q)).flatten := by
    intro j
    induction j with
    | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
    | succ j ih =>
      have h := add (List.replicate j (At.rotate q)).flatten (At.rotate q)
      rw [Sec72.flatten_replicate_succ, Nat.succ_mul]
      omega
  let B := φ (T.can i A) + (c+10)
  let j := (γ + 1) * B + 1
  have occ : (List.replicate j (At.rotate q)).flatten <:+:
      T.can i (List.replicate (γ + 1 + j) A).flatten := by
    rw [hcan (γ + 1 + j) (by omega), show γ + 1 + j - γ = j + 1 by omega]
    exact (rotation_infix At q j).trans ⟨Tw, S, rfl⟩
  have h : j * φ (At.rotate q) ≤ (γ + 1 + j) * B :=
    (lo j).trans ((mono occ).trans (power_bound T hn hi h3 φ mono cut right add A _))
  change φ (At.rotate q) ≤ B
  by_contra hbad
  have step : j * (B + 1) ≤ j * φ (At.rotate q) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul (γ + 1) j B] at h
  rw [Nat.mul_succ] at step
  have hj : j = (γ + 1) * B + 1 := rfl
  omega

end Burnside253
end

-- Burnside253/Limit
section
-- Adapted from Burnside367.Limit. GPL-3.0-only. Changes in CHANGES.md.





/-! Stabilisation and the Burnside quotient. No inter-rank
refinement of triangles. The inherited rank-two restriction in RelSpecAt
is deliberately excluded. -/
namespace Burnside253
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c
variable {m n : ℕ} {R : ℕ∞} {i : ℕ}

open Packing in
theorem period_estimate (T : Tower m n 10 0 R) (hn : 110 ≤ n) (hi : (i : ℕ∞) ≤ R) (h3 : T.IH3At (i+1))
    {A Tw At S : Wd m} {γ : ℕ}
    (hcan : ∀ K, γ ≤ K → T.can i (List.replicate K A).flatten =
      Tw ++ (List.replicate (K-γ) At).flatten ++ S) :
    ∀ q, score (Rt T (i+1)) (At.rotate q) ≤ score (Rt T (i+1)) (T.can i A) + 31 :=
  period_bound T hn hi h3 (score _) (mono _) (cut (rt_rot T h3))
    (fun h => Packing.right (rt_rot T h3) h) (Packing.add _) hcan

open Tight

theorem tight_period (T : Tower m n 10 0 R) (hn : 110 ≤ n) (hi : (i : ℕ∞) ≤ R) (h3 : T.IH3At (i+1))
    {A Tw At S : Wd m} {γ : ℕ}
    (hcan : ∀ K, γ ≤ K → T.can i (List.replicate K A).flatten =
      Tw ++ (List.replicate (K-γ) At).flatten ++ S) :
    ∀ q, score (Rt T (i+1)) (At.rotate q) ≤ score (Rt T (i+1)) (T.can i A) + 20 :=
  period_bound T hn hi h3 (score _) (mono _) (cut (S:=Rt T (i+1)))
    (fun h => Tight.right (rt_rot T h3) h) (Tight.add _) hcan

variable (T : TowerFull m n 10 0 ⊤)

/-- Explicit finiteness of the signed alphabet, independent of product instances. -/
instance finiteSignedAlphabet (m : ℕ) : Finite (Fin m × Bool) := by
  let code : Fin m × Bool → Fin (2*m) := fun ⟨i,b⟩ =>
    ⟨if b then i.val+m else i.val, by split <;> omega⟩
  exact Finite.of_injective code (by
    rintro ⟨i,b⟩ ⟨j,c⟩ eq
    have hval := congrArg Fin.val eq
    cases b <;> cases c <;> simp [code] at hval ⊢ <;> omega)

theorem eventual_zero (U : Wd m) :
    ∃ i₀, ∀ j, i₀ ≤ j → score (Rt T.toTower (j+1)) U = 0 := by
  obtain ⟨r, hr⟩ := S8b.exists_bound (List.finite_length_le (Fin m × Bool) U.length)
    (fun b k => ∀ j, (List.replicate n b).flatten ∈ T.Rel j → j ≤ k)
    (by
      intro b _
      by_cases h : ∃ j₀, (List.replicate n b).flatten ∈ T.Rel j₀
      · obtain ⟨j₀, hj₀⟩ := h
        refine ⟨j₀, fun j hj => ?_⟩
        by_contra hlt
        exact Set.disjoint_left.mp (T.ih3_disj j j₀ le_top le_top (by omega)) hj hj₀
      · exact ⟨0, fun j hj => absurd ⟨j, hj⟩ h⟩)
  refine ⟨r, fun j hj => ?_⟩
  have h3 := T.toTower.ih3At (by omega : 1 ≤ j+1) le_top
  apply Tight.zero (rt_rot T.toTower h3) (le_refl 10)
  intro b hb hin
  have hl := hin.length_le
  rw [length_flatten_replicate] at hl
  obtain ⟨k, hk, hP⟩ := hr b (show b.length ≤ U.length by omega)
  have := hP (j + 1) hb
  omega

/-- New proof without inter-rank refinement of dec. -/
theorem stable_product (hn : 164 ≤ n) {A B : Wd m}
    (hA : ∀ i, A ∈ T.Can i) (hB : ∀ i, B ∈ T.Can i) :
    ∃ r, T.toTower.Stable (A ++ B) r := by
  obtain ⟨a,ha⟩ := eventual_zero T A
  obtain ⟨b,hb⟩ := eventual_zero T B
  refine ⟨max a b, ?_⟩
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have h3 := T.toTower.ih3At (by omega : 1 ≤ j+1) le_top
    have rot := rt_rot T.toTower h3
    have scoreAB := product_bound T.toTower (rk_top j) h3 (score _) (mono _) (cut (S:=Rt T.toTower (j+1)))
      (fun h => Tight.right rot h) A B
    rw [T.ih6 j le_top _ (hA j), T.ih6 j le_top _ (hB j),
        ha j (by omega), hb j (by omega)] at scoreAB
    have keep : T.can j (A ++ B) ∈ T.Can (j+1) := by
      apply T.ih4 j le_top _ (T.toTower.can_mem j le_top _)
      intro u v hu hf hv
      have up := Tight.mono (Rt T.toTower (j+1)) hv
      have hlen := block_lt (S := Rt T.toTower (j+1)) hu
        (rt_prim T.toTower h3 _ hu).length_pos hf
      have z := Nat.mul_le_mul_right u.length
        (show score (Rt T.toTower (j+1)) v + 10 ≤ 30 by omega)
      have z' := Nat.mul_le_mul_right u.length hn
      omega
    rw [T.can_succ j le_top, T.ih6 (j+1) le_top _ keep, ih]

theorem stabilize (hn : 164 ≤ n) :
    ∀ A : Wd m, ∃ r, T.toTower.Stable A r := by
  intro A
  induction A using List.reverseRecOn with
  | nil =>
    refine ⟨0, T.toTower.stable_of_can_mem (fun i => ?_)⟩
    rw [T.can_zero, FreeGroup.IsReduced.nil.reduce_eq]
    exact T.toTower.mem_can_of_cubeFree (by omega) FreeGroup.IsReduced.nil
      (Tower.cubeFree_of_length_lt (by simp)) i le_top
  | append_singleton A x ih =>
    obtain ⟨s, hs⟩ := ih
    have hA1 := T.toTower.stable_mem hs
    have hx : ∀ i, [x] ∈ T.Can i := fun i =>
      T.toTower.mem_can_of_cubeFree (by omega) FreeGroup.IsReduced.singleton (Tower.cubeFree_of_length_lt (by simp))
        i le_top
    obtain ⟨r₀, hr₀⟩ := stable_product T hn hA1 hx
    have key : ∀ i, s ≤ i → T.can i (A ++ [x]) = T.can i (T.can s A ++ [x]) := by
      intro i hi
      rw [← T.toTower.can_append_left (rk_top i) A [x], hs i hi]
    refine ⟨max r₀ s, ?_⟩
    intro i hi
    rw [key i (by omega), key (max r₀ s) (Nat.le_max_right _ _), hr₀ i (by omega),
      hr₀ (max r₀ s) (Nat.le_max_left _ _)]

variable (hn : 188 ≤ n)
include hn

/-- No change of literal period in the tail of the tower. -/
theorem keep_period {i γ : ℕ} {U L A Z : Wd m} (hu : U ∈ T.Can i)
    (hz : score (Rt T.toTower (i+1)) U = 0)
    (hne : FreeGroup.mk U ^ n ∉ T.toTower.N (i+1))
    (hc : Conj (T.toTower.N (i+1)) U A)
    (hshape : ∀ K, γ ≤ K → T.can i (List.replicate K U).flatten =
      L ++ (List.replicate (K-γ) A).flatten ++ Z) :
    ∃ (b : ℕ) (P Q : Wd m), ∀ K, b ≤ K → T.can (i+1) (List.replicate K U).flatten =
      P ++ (List.replicate (K-b) A).flatten ++ Q := by
  have h3 := T.toTower.ih3At (by omega : 1 ≤ i+1) le_top
  have ha : FreeGroup.mk A ^ n ∉ T.toTower.N (i+1) := fun h => hne (conj_pow_mem hc h)
  have hA := cycl_of_ihUpper T.toTower (rk_top i) le_rfl hshape
    (fun h => ha (T.toTower.N_mono (Nat.le_succ i) h))
  have bd : ∀ N, Bounded T.toTower (i+1) 32 (List.replicate N A).flatten := by
    intro N a v hrt hf hv
    by_contra! bad
    obtain ⟨q,b,hb,hp⟩ := large_rotation T.toTower h3 (k := 31) ha hrt hf hv bad
    have p := tight_period T.toTower (by omega) (rk_top i) h3 hshape q
    change score (Rt T.toTower (i+1)) (A.rotate q) ≤
      score (Rt T.toTower (i+1)) (T.can i U) + 20 at p
    rw [T.ih6 i le_top _ hu, hz] at p
    have e : Earn (Rt T.toTower (i+1)) (List.replicate 31 b).flatten 22 :=
      .block hb (rt_prim T.toTower h3 _ hb).length_pos ⟨31, List.infix_refl _⟩
        (by rw [length_flatten_replicate])
    have he := e.le.trans (Tight.mono _ hp.isInfix)
    omega
  obtain ⟨b,P,Q,h⟩ := fixed_period T.toTower (by decide : 32 ≤ 32) hn T.ih7 T.ih11 T.ih12 le_top hA ha bd
  exact shape_of_conj T.toTower T.ih7 T.ih11 T.ih12 (rk_top (i+1)) h ha hc

theorem stable_power (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) {U : Wd m} (hall : ∀ j, U ∈ T.Can j) :
    ∃ r, FreeGroup.mk U ^ n ∈ T.toTower.N r := by
  by_contra! hno
  obtain ⟨i₀,hz⟩ := eventual_zero T U
  obtain ⟨K,M,W,Z,A,hKM,hdisp,hconj⟩ := T.ih13 i₀ le_top U (hno i₀)
  have hc : Conj (T.toTower.N i₀) U A := hconj
  have hA : FreeGroup.mk A ^ n ∉ T.toTower.N i₀ := fun h => hno i₀ (conj_pow_mem hc h)
  have step : ∀ k, ∃ (b : ℕ) (P Q : Wd m), ∀ j, b ≤ j →
      T.can (i₀+k) (List.replicate j U).flatten = P ++ (List.replicate (j-b) A).flatten ++ Q := by
    intro k
    induction k with
    | zero =>
      refine ⟨M,W ++ (List.replicate (M-K) A).flatten,Z,fun j hj => ?_⟩
      rw [Nat.add_zero, hdisp j hj, show j-K = (M-K)+(j-M) by omega, flatten_replicate_add,
        List.append_assoc W]
      simp only [List.append_assoc]
    | succ k ih =>
      obtain ⟨b,P,Q,h⟩ := ih
      exact keep_period T hn (i := i₀+k) (hall (i₀+k)) (hz (i₀+k) (Nat.le_add_right _ _)) (hno ((i₀+k)+1))
        (conj_mono (T.toTower.N_mono (show i₀ ≤ i₀+k+1 by omega)) hc) h
  obtain ⟨c,k,hp,hk,he⟩ := S41.exists_primitive_root _ A le_rfl (ne_nil_of_pow_not_mem hA)
  have occ : ∀ i, ∃ B ∈ T.Can i, (List.replicate 10 c).flatten <:+: B := by
    intro i
    obtain ⟨b,P,Q,h⟩ := step i
    have hm := T.toTower.can_mem (i₀+i) le_top (List.replicate (b+10) U).flatten
    rw [h _ (by omega), Nat.add_sub_cancel_left] at hm
    have p : (List.replicate 10 c).flatten <+: (List.replicate 10 A).flatten := by
      rw [he, S41.pow_mul]
      exact S41.pow_prefix_pow c (Nat.le_mul_of_pos_right _ hk)
    exact ⟨_, T.toTower.can_mono_mem (by omega : i ≤ i₀+i) le_top hm,
      p.isInfix.trans ⟨P,Q,rfl⟩⟩
  obtain ⟨r,hr⟩ := T.lemma_8_5 hspec (by decide) (by omega) c hp occ
  apply hno (max i₀ r)
  apply conj_pow_mem (conj_mono (T.toTower.N_mono (Nat.le_max_left i₀ r)) hc)
  rw [he]
  exact pow_mem_of_root (Nat.le_max_right i₀ r) hr

theorem all_powers (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) : T.toTower.Prop86 := by
  intro g
  obtain ⟨r,hr⟩ := stabilize T (by omega) g.toWord
  obtain ⟨k,hk⟩ := stable_power T hn hspec (T.toTower.stable_mem hr)
  have e := T.toTower.can_equiv (rk_top r) g.toWord
  rw [FreeGroup.mk_toWord] at e
  exact ⟨max r k, S8b.pow_mem_of_equiv (T.toTower.N_mono (Nat.le_max_left r k) e)
    (T.toTower.N_mono (Nat.le_max_right r k) hk)⟩

set_option maxRecDepth 4096 in
/-- Equality (17.J), both inclusions. -/
theorem kernel_union (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) :
    T.toTower.K = Subgroup.normalClosure (powers m n) := by
  apply le_antisymm
  · rintro g ⟨j,hg⟩
    change g ∈ relN T.Rel j at hg
    suffices hle : relN T.Rel j ≤ Subgroup.normalClosure (powers m n) from hle hg
    apply Subgroup.normalClosure_le_normal
    rintro x ⟨w,⟨k,_,hw⟩,rfl⟩
    cases k with
    | zero =>
      rw [T.ih3_zero] at hw
      obtain rfl := Set.mem_singleton_iff.mp hw
      exact one_mem _
    | succ k =>
      obtain ⟨a,_,_,rfl⟩ := T.ih3_pow _ le_top (by omega) _ hw
      exact Subgroup.subset_normalClosure ⟨_, Tower.mk_flatten_replicate n a⟩
  · apply Subgroup.normalClosure_le_normal
    intro g hg
    obtain ⟨w,hw⟩ := (show ∃ w : FreeGroup (Fin m), g = w ^ n from hg)
    rw [hw]
    exact all_powers T hn hspec w

theorem infinite_of_tower (hm : 2 ≤ m) (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) :
    Infinite (Burnside m n) :=
  T.toTower.infinite_burnside hm (by omega) (all_powers T hn hspec)

end Burnside253
end

-- Burnside253/Line
section
-- Parts of the two-triangle argument adapted from Burnside253/Subword.lean.
-- GPL-3.0-only. New line normalization proof, Dec 2026.





/-! # No gain of packing score for a normalized periodic segment

The interface exposes only old-rank canonical operations, current roots,
and their same-rank overlap estimate. In particular the theorem does not
use IH 13 or assume the construction of the next canonical map.
-/
namespace Burnside253
open BurnsideOdd BurnsideOdd.S72 Packing

variable {m n i : ℕ} {R : ℕ∞}

def RootOverlap (T : Tower m n 10 0 R) (i : ℕ) : Prop :=
  ∀ x y c, x ∈ Rt T (i+1) → y ∈ Rt T (i+1) →
    c <+: (List.replicate n x).flatten → c <+: (List.replicate n y).flatten →
    x ≠ y → x.length ≤ y.length → c.length < 11*x.length

private theorem match_of_le (T : Tower m n 10 0 R) (hn : 110 ≤ n)
    (h3 : T.IH3At (i+1)) (h5 : RootOverlap T i) {a b U : Wd m}
    (ha : a ∈ Rt T (i+1)) (hb : b ∈ Rt T (i+1)) (fa : FracPower a U)
    (fb : FracPower b U) (le : a.length ≤ b.length) (len : 11*a.length ≤ U.length) :
    a.length = b.length := by
  have pa := (rt_prim T h3 _ ha).length_pos
  have pb := (rt_prim T h3 _ hb).length_pos
  obtain ⟨j,hj⟩ := S44.rot_pow_prefix pa fa len
  obtain ⟨v,N,hv⟩ := S44b.frac_prefix_rot pb (S44.frac_infix fb hj.isInfix)
  have pref : (List.replicate 11 (a.rotate j)).flatten <+:
      (List.replicate n (b.rotate v)).flatten := by
    apply S44b.prefix_pow_comparable hv (List.prefix_refl _)
    rw [length_flatten_replicate,length_flatten_replicate,List.length_rotate,List.length_rotate]
    exact Nat.mul_le_mul (by omega) le
  by_contra h
  have neq : a.rotate j ≠ b.rotate v := fun e => h
    (by simpa only [List.length_rotate] using congrArg List.length e)
  have bad := h5 _ _ _ (rt_rot T h3 _ ha j) (rt_rot T h3 _ hb v)
    (S41.pow_prefix_pow _ (by omega)) pref neq (by simpa using le)
  rw [length_flatten_replicate] at bad
  omega

def towerLines (T : Tower m n 10 0 R) (hn : 110 ≤ n) (h3 : T.IH3At (i+1))
    (h5 : RootOverlap T i) : Descent.Lines (Fin m × Bool) where
  read p X := ∃ a ∈ Rt T (i+1), a.length = p ∧ FracPower a X
  pos := by
    rintro p X ⟨a,ha,rfl,_⟩
    exact (rt_prim T h3 _ ha).length_pos
  sub := by
    rintro p X Y ⟨a,ha,rfl,f⟩ h
    exact ⟨a,ha,rfl,S44.frac_infix f h⟩
  per := by
    rintro p X ⟨a,_,rfl,h⟩
    exact h.period
  overlap := by
    rintro p q X ⟨a,ha,rfl,f⟩ ⟨b,hb,rfl,g⟩ h
    rcases Nat.le_total a.length b.length with l|l
    · exact match_of_le T hn h3 h5 ha hb f g l (by omega)
    · exact (match_of_le T hn h3 h5 hb ha g f l (by omega)).symm

theorem score_le_energy (T : Tower m n 10 0 R) (hn : 110 ≤ n)
    (h3 : T.IH3At (i+1)) (h5 : RootOverlap T i) (X : Wd m) :
    score (Rt T (i+1)) X ≤ Descent.energy (towerLines T hn h3 h5) X := by
  suffices aux : ∀ {U : Wd m} {k}, Earn (Rt T (i+1)) U k →
      Descent.Pack (towerLines T hn h3 h5) U k from (aux (optimal _ _)).le
  intro U k e
  induction e with
  | skip => exact .empty _
  | @block a W k ha _ f l => exact .piece (p := a.length) ⟨a,ha,rfl,f⟩ l
  | join _ _ a b => exact .join a b

private theorem thin_of_free (T : Tower m n 10 0 R) (hn : 110 ≤ n)
    (h3 : T.IH3At (i+1)) (h5 : RootOverlap T i) {X : Wd m}
    (free : T.Free i X) : Descent.Thin (towerLines T hn h3 h5) 10 X := by
  rintro _ U ⟨a,ha,rfl,f⟩ h
  exact Nat.le_of_lt (Sec72.Free.bnd (rt_rot T h3) ha ((tfree_iff T i _).mp free) U h f)

theorem raw_bound (T : Tower m n 10 0 R) (hn : 110 ≤ n)
    (h3 : T.IH3At (i+1)) (h5 : RootOverlap T i) {b : Wd m}
    (hb : b ∈ Rt T (i+1)) (k : ℕ) :
    score (Rt T (i+1)) (List.replicate k b).flatten ≤ k - 20 := by
  let S := towerLines T hn h3 h5
  let X := (List.replicate k b).flatten
  have rb : S.read b.length X := ⟨b,hb,rfl,k,List.infix_rfl⟩
  have win : Descent.Window S X b.length 0 0 := by
    intro d L U P e r l
    exact ⟨S.overlap r (S.sub rb ⟨L,P,e⟩) (by omega),Nat.zero_le _,Nat.zero_le _⟩
  have w := (Descent.optimum S X).in_window win [] [] (by simp)
  have len : X.length = k*b.length := length_flatten_replicate _ _
  refine Nat.le_trans (score_le_energy T hn h3 h5 X) ?_
  change Descent.energy S X ≤ k - 20
  rcases w with h|h
  · omega
  · have := Nat.le_of_mul_le_mul_right
      (show (Descent.energy S X+20)*b.length ≤ k*b.length by omega) (S.pos rb)
    omega

/-- Old IH 12 twice, and IH 9 once per side. A long segment cannot be
swallowed by the short input sides. -/
theorem trim_period (T : Tower m n 10 0 R) (hn : 110 ≤ n)
    (h7 : T.H7) (h12 : T.H12 0) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i+1))
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (h5 : RootOverlap T i) {U A : Wd m} {p : ℕ}
    (hA : A ∈ T.Can i) (hin : U <:+: A) (r : (towerLines T hn h3 h5).read p U)
    (lo : 31*p ≤ U.length) :
    Descent.Trim (towerLines T hn h3 h5) U (T.can i U) := by
  let S := towerLines T hn h3 h5
  have hp := S.pos r
  have short : ∀ {X}, T.Free i X → Descent.Thin S 10 X := fun f =>
    thin_of_free T hn h3 h5 f
  have hs := T.sideFree_zero i h3
  obtain ⟨L,Rr,e⟩ := hin
  obtain ⟨P,D,F,t,e₁,e₂⟩ := h12 i hi A (L++U) hA ⟨Rr,e⟩
  obtain ⟨fd,_,ff⟩ := hs D [] F t
  rcases List.append_eq_append_iff.mp e₁ with ⟨M,ep,eu⟩|⟨Z,_,ed⟩
  · have cand : L ++ (M++F) ∈ T.Can i := by
      have h := T.can_mem i hi (L++U)
      rw [e₂,ep,List.append_assoc] at h
      exact h
    obtain ⟨B,G,W,s,e₃,e₄⟩ := T.ih12_suffix h7 h12 (i := i)
      (by rw [Nat.add_zero];exact hi) cand (List.suffix_append _ _)
    obtain ⟨_,fb,fg⟩ := hs [] B G s
    have df := T.triAt_cls t
    have bg := T.triAt_cls s
    rw [T.cls_nil,mul_one] at df
    rw [T.cls_nil,one_mul] at bg
    have eq : T.can i U = T.can i (M++F) := by
      apply (T.cls_eq_iff hi).mp
      rw [eu,T.cls_append,T.cls_append,df]
    rcases List.append_eq_append_iff.mp e₃ with ⟨Z,eb,_⟩|⟨V,em,ew⟩
    · have sm : Descent.Thin S 10 M := Descent.Thin.sub (short fb) (show M <:+: B from ⟨[],Z,eb.symm⟩)
      have su : Descent.Thin S 20 U := by rw [eu];exact Descent.Thin.join sm (short fd)
      have := su r List.infix_rfl
      omega
    · have ce : T.can i U = G++V++F := by rw [eq,e₄,ew,List.append_assoc]
      have can := T.can_mem i hi U
      rw [ce] at can
      refine .inl ⟨B,V,D,G,F,by rw [eu,em],ce,short fb,short fd,short fg,short ff,?_,?_⟩
      · rintro ⟨Z,ez⟩
        by_cases h : Z = []
        · rw [← ez,h,List.nil_append]
        have zi : Z <:+: G++V++F := ⟨[],B++V++F,by rw [← ez];simp [List.append_assoc]⟩
        have zc : T.cls i Z = 1 := by
          rw [← ez,T.cls_append] at bg
          exact mul_right_cancel (bg.symm.trans (one_mul _).symm)
        exact (h9 _ Z can zi h ((T.cls_eq_one_iff i Z).mp zc)).elim
      · rintro ⟨Z,ez⟩
        by_cases h : Z = []
        · rw [← ez,h,List.append_nil]
        have zi : Z <:+: G++V++F :=
          ⟨G++V++D,[],by rw [← ez,List.append_nil,List.append_assoc]⟩
        have zc : T.cls i Z = 1 := by
          rw [← ez,T.cls_append] at df
          exact mul_left_cancel (df.symm.trans (mul_one _).symm)
        exact (h9 _ Z can zi h ((T.cls_eq_one_iff i Z).mp zc)).elim
  · have := short fd r (show U <:+: D from ⟨Z,[],by rw [List.append_nil,ed]⟩)
    omega

/-- No rounding loss, including a fractional right edge. -/
theorem line_bound_exact (T : Tower m n 10 0 R) (hn : 110 ≤ n)
    (h7 : T.H7) (h12 : T.H12 0) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i+1))
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (h5 : RootOverlap T i) {b A U : Wd m}
    (hb : b ∈ Rt T (i+1)) (hf : FracPower b U)
    (lo : 31*b.length ≤ U.length) (hA : A ∈ T.Can i) (hin : U <:+: A) :
    (score (Rt T (i+1)) (T.can i U) + 20)*b.length ≤ U.length := by
  have r : (towerLines T hn h3 h5).read b.length U := ⟨b,hb,rfl,hf⟩
  have t := trim_period T hn h7 h12 hi h3 h9 h5 hA hin r lo
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (score_le_energy T hn h3 h5 (T.can i U)) 20)) (t.line_exact r lo)

/-- Fractional form of the line estimate. -/
theorem line_bound_frac (T : Tower m n 10 0 R) (hn : 110 ≤ n)
    (h7 : T.H7) (h12 : T.H12 0) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i+1))
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (h5 : RootOverlap T i) {b A U : Wd m} {k : ℕ}
    (hb : b ∈ Rt T (i+1)) (hf : FracPower b U)
    (lo : 31*b.length ≤ U.length) (upper : U.length ≤ k*b.length)
    (hA : A ∈ T.Can i) (hin : U <:+: A) :
    score (Rt T (i+1)) (T.can i U) ≤ k - 20 := by
  have h := line_bound_exact T hn h7 h12 hi h3 h9 h5 hb hf lo hA hin
  have := Nat.le_of_mul_le_mul_right (Nat.le_trans h upper) (rt_prim T h3 _ hb).length_pos
  omega

theorem line_bound (T : Tower m n 10 0 R) (hn : 110 ≤ n)
    (h7 : T.H7) (h12 : T.H12 0) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i+1))
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (h5 : RootOverlap T i) {b A : Wd m} {k : ℕ}
    (hb : b ∈ Rt T (i+1)) (hk : 31 ≤ k)
    (hA : A ∈ T.Can i) (hin : (List.replicate k b).flatten <:+: A) :
    score (Rt T (i+1)) (T.can i (List.replicate k b).flatten) ≤ k-20 := by
  exact line_bound_frac T hn h7 h12 hi h3 h9 h5 hb ⟨k,List.infix_rfl⟩
    (by rw [length_flatten_replicate];exact Nat.mul_le_mul_right _ hk)
    (by rw [length_flatten_replicate]) hA hin

end Burnside253
end

-- Burnside253/Cycle
section
-- Adapted from Burnside367, Dec 2026. GPL-3.0-only. See CHANGES.md.

namespace Burnside253
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c Packing
variable {m n : ℕ} {R : ℕ∞} {i : ℕ}

theorem rotate_infix_sq {α : Type*} (A : List α) (k : ℕ) : A.rotate k <:+: A ++ A := by
  rw [List.rotate_eq_drop_append_take_mod]
  refine ⟨A.take (k % A.length), A.drop (k % A.length), ?_⟩
  have e := List.take_append_drop (k % A.length) A
  calc A.take (k % A.length) ++ (A.drop (k % A.length) ++ A.take (k % A.length)) ++
        A.drop (k % A.length)
      = (A.take (k % A.length) ++ A.drop (k % A.length)) ++
          (A.take (k % A.length) ++ A.drop (k % A.length)) := by simp only [List.append_assoc]
    _ = A ++ A := by rw [e]

theorem conj_rot {N : Subgroup (FreeGroup (Fin m))} (A : Wd m) (j : ℕ) : Conj N A (A.rotate j) := by
  obtain ⟨t, d, hA, hrot⟩ : ∃ t d : Wd m, A = t ++ d ∧ A.rotate j = d ++ t :=
    ⟨A.take (j % A.length), A.drop (j % A.length), (List.take_append_drop _ _).symm,
      List.rotate_eq_drop_append_take_mod⟩
  refine ⟨(FreeGroup.mk t)⁻¹, ?_⟩
  rw [hrot, hA, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
  have e : (FreeGroup.mk t)⁻¹ * (FreeGroup.mk t * FreeGroup.mk d) * (FreeGroup.mk t)⁻¹⁻¹ *
      (FreeGroup.mk d * FreeGroup.mk t)⁻¹ = 1 := by group
  rw [e]
  exact one_mem _


variable (T : Tower m n 10 0 R)

def ShortPeriod (i k : ℕ) : Prop :=
  ∀ X : Wd m, FreeGroup.mk X ^ n ∉ relN T.Rel (i+1) →
    ∃ B : Wd m, B ∈ T.Cycl i ∧ Conj (relN T.Rel (i+1)) X B ∧
      ∀ N, Bounded T (i+1) k (List.replicate N B).flatten

/-- Only full powers taken from actual old canonical words are tested. -/
def NormalLine (i : ℕ) : Prop :=
  ∀ {b A : Wd m} {k : ℕ}, b ∈ Rt T (i+1) → 31 ≤ k → A ∈ T.Can i →
     (List.replicate k b).flatten <:+: A →
     score (Rt T (i+1)) (T.can i (List.replicate k b).flatten) ≤ k - 20

theorem turn_conj {b U V : Wd m} (hb : b ∈ Rt T (i+1))
    (he : U ++ V = (List.replicate n b).flatten) (Z : Wd m) :
    Conj (relN T.Rel (i+1)) (U ++ Z) (FreeGroup.invRev V ++ Z) := by
  refine ⟨1, ?_⟩
  rw [one_mul, inv_one, mul_one, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
      ← FreeGroup.inv_mk, mul_inv_rev, inv_inv, ← mul_assoc,
      mul_inv_cancel_right, FreeGroup.mul_mk, he]
  exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨i+1, le_rfl, hb⟩)

theorem full_turn (h7 : T.H7) (h12 : T.H12 0) (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i+1)) (line : NormalLine T i)
    {Y A b Z : Wd m} {q d k : ℕ} (hk : k + d = n) (hd : 31 ≤ d) (gap : 82 + d < k)
    (hc : A ∈ T.Cycl i) (hb : b ∈ Rt T (i+1))
    (he : (List.replicate k b).flatten ++ Z = A.rotate q)
    (hbd : score (Rt T (i+1)) (A.rotate q) ≤ score (Rt T (i+1)) (T.can i Y) + 31) :
    ∃ W, Conj (relN T.Rel (i+1)) (A.rotate q) W ∧
      score (Rt T (i+1)) (T.can i W) + (k-d-82) ≤ score (Rt T (i+1)) (T.can i Y) := by
  let L := Rt T (i+1)
  let U := (List.replicate k b).flatten
  let V := FreeGroup.invRev (List.replicate d b).flatten
  have hrot := rt_rot T h3
  have e1 : k-20 ≤ score L U :=
    (Earn.block hb (rt_prim T h3 _ hb).length_pos
      (show FracPower b U from ⟨k, List.infix_refl _⟩)
      (k := k-20) (by unfold U; rw [length_flatten_replicate, Nat.sub_add_cancel (by omega)])).le
  obtain ⟨l,r,hA⟩ := cycl_witness T hc
  have hsq : A ++ A <:+: l ++ (List.replicate 10 A).flatten ++ r := by
    rw [← S41.pow_two]
    exact (S41.pow_prefix_pow A (by decide : 2 ≤ 10)).isInfix.trans ⟨l,r,rfl⟩
  have hsub : U ++ Z <:+: l ++ (List.replicate 10 A).flatten ++ r := by
    unfold U
    rw [he]
    exact (rotate_infix_sq A q).trans hsq
  have hV : V <:+: FreeGroup.invRev (l ++ (List.replicate 10 A).flatten ++ r) :=
    S41.infix_invRev ((S41.pow_prefix_pow b (by omega : d ≤ k)).isInfix.trans
      ((List.prefix_append U Z).isInfix.trans hsub))
  have hm : FreeGroup.invRev (l ++ (List.replicate 10 A).flatten ++ r) ∈ T.Can i := by
    have e := T.can_mem i hi (FreeGroup.invRev (l ++ (List.replicate 10 A).flatten ++ r))
    rw [h7 i hi, T.ih6 i hi _ hA] at e
    exact e

  have e3 : score L (T.can i V) ≤ d-20 := by
    unfold V at hV ⊢
    rw [S41.invRev_pow] at hV ⊢
    exact line (rt_inv T h3 _ hb) hd hm hV
  have e4 := subword_bound T h7 h12 hi h3 (score L) (mono _) (two_sides hrot)
    (fun h => Packing.left hrot h) (fun h => Packing.right hrot h)
    (fun h => Packing.zero hrot le_rfl h) hA ((List.suffix_append U Z).isInfix.trans hsub)
  have e5 := product_bound T hi h3 (score L) (mono _) (cut hrot)
    (fun h => Packing.right hrot h) V Z
  have e6 := Packing.add L U Z
  rw [← he] at hbd ⊢
  refine ⟨V ++ Z, turn_conj T hb (V := (List.replicate d b).flatten)
    (by rw [← flatten_replicate_add, hk]) Z, ?_⟩
  change score L (U ++ Z) ≤ score L (T.can i Y) + 31 at hbd
  change score L (T.can i (V ++ Z)) + (k-d-82) ≤ score L (T.can i Y)
  omega

end Burnside253
end

-- Burnside253/RepeatPack
section
-- Ported from Burnside367, adapted for cost 10 in Dec 2026. GPL-3.0-only. See CHANGES.md.







/-! A block of j full copies with an unbordered cyclic cut earns j−9.
The choice of cut is free on each block. A split costs at most ten,
even when neither fragment has an integral number of copies. -/
namespace Burnside253.Pack10
open BurnsideOdd BurnsideOdd.S72 Geometry Windows
variable {α : Type} {S : Set (List α)} {X Y Z : List α}

inductive Earn (S : Set (List α)) : List α → ℕ → Prop
  | skip (X : List α) : Earn S X 0
  | block {a : List α} {k : ℕ} (ha : a ∈ S) (hp : Primitive a)
      (cl : (lineOf a hp 0).clean 0) : Earn S (List.replicate (k+9) a).flatten k
  | join {U V : List α} {j k : ℕ} : Earn S U j → Earn S V k → Earn S (U ++ V) (j+k)

theorem Earn.bound {k} (e : Earn S X k) : k ≤ X.length := by
  induction e with
  | skip => omega
  | block ha hp cl =>
    rw [length_flatten_replicate]
    exact le_trans (Nat.le_add_right _ 9) (Nat.le_mul_of_pos_right _ hp.length_pos)
  | join _ _ l r => rw [List.length_append]; omega

noncomputable def score (S : Set (List α)) (X : List α) : ℕ := by
  classical
  exact Nat.findGreatest (Earn S X) X.length

theorem optimal (S : Set (List α)) (X : List α) : Earn S X (score S X) := by
  classical
  by_cases h : score S X = 0
  · rw [h]; exact .skip X
  · exact Nat.findGreatest_of_ne_zero (P := Earn S X) (n := X.length) rfl h

theorem Earn.le {k} (e : Earn S X k) : k ≤ score S X := by
  classical
  by_contra! he
  exact Nat.findGreatest_is_greatest (P := Earn S X) he e.bound e

theorem add (S : Set (List α)) (X Y : List α) :
    score S X + score S Y ≤ score S (X ++ Y) :=
  (Earn.join (optimal S X) (optimal S Y)).le

theorem mono (S : Set (List α)) {U V : List α} (h : U <:+: V) : score S U ≤ score S V := by
  obtain ⟨L,R,rfl⟩ := h
  have h1 := add S L U
  have h2 := add S (L ++ U) R
  omega

variable {a : List α}

theorem full (rot : ∀ a ∈ S, ∀ k, a.rotate k ∈ S) (ha : a ∈ S) (hp : Primitive a)
    (k : ℕ) : k-10 ≤ score S (List.replicate k a).flatten := by
  by_cases z : k ≤ 10
  · omega
  obtain ⟨s,lt,clean⟩ := (lineOf a hp 0).exists_clean
  change s < a.length at lt
  have pr := L515.primitive_rotate hp s
  have cl : (lineOf (a.rotate s) pr 0).clean 0 := by
    apply (Line.clean_transfer (x:=lineOf a hp 0) (s:=s) (by exact (List.length_rotate ..).symm) ?_).mp clean
    intro i
    apply Option.some.inj
    rw [lineOf_pw,lineOf_pw,Sec72.pw_rotate]
    simp only [Nat.add_zero, Nat.add_comm]
  have sub : (List.replicate (k-10+9) (a.rotate s)).flatten <:+: (List.replicate k a).flatten := by
    have e := Sec72.pow_split (a.take s) (a.drop s) (k-10+9)
    rw [List.take_append_drop,show k-10+9+1=k by omega] at e
    rw [List.rotate_eq_drop_append_take lt.le]
    exact ⟨_,_,e.symm⟩
  exact (Earn.block (k:=k-10) (rot a ha s) pr cl).le.trans (mono _ sub)

theorem zero (_rot : ∀ a ∈ S, ∀ k, a.rotate k ∈ S) {t : ℕ}
    (ht : t ≤ 10) (hs : Sec72.Free S t X) : score S X = 0 := by
  suffices aux : ∀ {U k}, Earn S U k → Sec72.Free S t U → k = 0 from aux (optimal S X) hs
  intro U k e
  induction e with
  | skip => intros; rfl
  | @block a k ha hp cl =>
    intro h
    by_contra! nz
    exact h a ha (S41.pow_prefix_pow a (by omega : t ≤ k+9)).isInfix
  | @join U V j k _ _ ih1 ih2 =>
    intro h
    rw [ih1 (fun a ha hu => h a ha (hu.trans (List.prefix_append U V).isInfix)),
        ih2 (fun a ha hu => h a ha (hu.trans (List.suffix_append U V).isInfix))]

private theorem partial_lt {m : ℕ} (ha : a ∈ S) (hp : Primitive a)
    (cl : (lineOf a hp 0).clean 0)
    (part : X <+: (List.replicate m a).flatten ∨ X <:+ (List.replicate m a).flatten) :
    X.length < (score S X + 10)*a.length := by
  by_contra! bad
  let t := score S X+10
  have le : t ≤ m := by
    have len := part.elim List.IsPrefix.length_le List.IsSuffix.length_le
    rw [length_flatten_replicate] at len
    exact Nat.le_of_mul_le_mul_right (bad.trans len) hp.length_pos
  have sub : (List.replicate t a).flatten <:+: X := by
    rcases part with h|h
    · exact (List.prefix_of_prefix_length_le (S41.pow_prefix_pow a le) h
        (by rw [length_flatten_replicate];exact bad)).isInfix
    have suf : (List.replicate t a).flatten <:+ (List.replicate m a).flatten :=
      ⟨(List.replicate (m-t) a).flatten,by rw [←flatten_replicate_add,Nat.sub_add_cancel le]⟩
    exact (List.suffix_of_suffix_length_le suf h (by rw [length_flatten_replicate];exact bad)).isInfix
  exact Nat.not_succ_le_self _ ((Earn.block (k:=score S X+1) ha hp cl).le.trans (mono _ sub))

theorem split {Z : List α} {k} (e : Earn S Z k) :
    ∀ X Y, Z = X ++ Y → k ≤ score S X + score S Y + 10 := by
  induction e with
  | skip => intros; omega
  | @block a k ha hp cl =>
    intro X Y eq
    have b1 := partial_lt ha hp cl (.inl (show X <+: (List.replicate (k+9) a).flatten from ⟨Y,eq.symm⟩))
    have b2 := partial_lt ha hp cl (.inr (show Y <:+ (List.replicate (k+9) a).flatten from ⟨X,eq.symm⟩))
    have h := congrArg List.length eq
    rw [List.length_append,length_flatten_replicate] at h
    by_contra! bad
    have m := Nat.mul_le_mul_right a.length
      (show score S X + score S Y + 10 + 10 ≤ k+9 by omega)
    simp only [Nat.add_mul] at b1 b2 h m
    omega
  | @join U V j k eu ev i1 i2 =>
    intro X Y h
    rcases List.append_eq_append_iff.mp h with ⟨A,hx,hv⟩|⟨A,hu,hy⟩
    · subst X
      have l := add S U A
      have r := i2 A Y hv
      have := eu.le
      omega
    subst Y
    have r := add S A V
    have l := i1 X A hu
    have := ev.le
    omega

theorem cut (_rot : ∀ a ∈ S, ∀ k, a.rotate k ∈ S) (X Y) :
    score S (X ++ Y) ≤ score S X + score S Y + 10 :=
  split (optimal S (X ++ Y)) X Y rfl

theorem left (rot : ∀ a ∈ S, ∀ k, a.rotate k ∈ S)
    (hs : Sec72.Free S 10 X) : score S (X ++ Y) ≤ score S Y + 10 := by
  simpa only [zero rot (by decide) hs,Nat.zero_add] using cut rot X Y

theorem right (rot : ∀ a ∈ S, ∀ k, a.rotate k ∈ S)
    (hs : Sec72.Free S 10 Y) : score S (X ++ Y) ≤ score S X + 10 := by
  simpa only [zero rot (by decide) hs,Nat.add_zero] using cut rot X Y

private theorem agree_period (D : Roots α) {b : List α} {m : ℕ}
    (ha : a ∈ D.set) (hp : Primitive a) (cl : (lineOf a hp 0).clean 0)
    (hb : b ∈ D.set) (long : 10 ≤ m) (f : FracPower b (List.replicate m a).flatten) :
    a.length = b.length := by
  obtain ⟨r,h⟩ := f.letters
  let x := lineOf a hp 0
  let y := lineOf b (D.primitive b hb) r
  have ca : D.family.current x := ⟨_,ha,0,rfl⟩
  have cb : D.family.current y := ⟨_,hb,r,rfl⟩
  have mt : Match x y 0 (10*a.length) := by
    intro i _ lt
    have sz : i < (List.replicate m a).flatten.length := by
      rw [length_flatten_replicate]
      exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right _ long)
    apply Option.some.inj
    rw [show x = lineOf a hp 0 from rfl,show y = lineOf b (D.primitive b hb) r from rfl,
      lineOf_pw,lineOf_pw,Nat.zero_add,←h i sz,List.getElem?_eq_getElem sz]
    exact pw_eq_of_prefix (List.prefix_refl _) sz
  have eq : x=y := by
    by_contra ne
    exact mt.no_clean_left ca cb ne (r:=0) le_rfl le_rfl cl
  exact congrArg Line.p eq

theorem raw_estimate (D : Roots α) {b U : List α} (hb : b ∈ D.set) (hU : FracPower b U) :
    score D.set U = 0 ∨ (score D.set U + 9)*b.length ≤ U.length := by
  suffices prop : ∀ {X k}, Earn D.set X k → FracPower b X →
      k = 0 ∨ (k + 9)*b.length ≤ X.length from prop (optimal _ _) hU
  intro X k ex
  induction ex with
  | skip => exact fun _ => Or.inl rfl
  | @block a k ha hp cl =>
    intro g
    by_cases z : k = 0
    · exact .inl z
    right
    rw [length_flatten_replicate,agree_period D ha hp cl hb (by omega) g]
  | @join A B j k _ _ qa qb =>
    intro f
    specialize qa (Sec72.fracPower_infix f List.infix_append_left)
    specialize qb (Sec72.fracPower_infix f List.infix_append_right)
    rw [List.length_append]
    rcases qa with rfl|qa
    · rw [Nat.zero_add];omega
    rcases qb with rfl|qb
    · rw [Nat.add_zero];omega
    right
    simp only [Nat.add_mul] at qa qb ⊢
    omega

variable {m n i : ℕ} {R : ℕ∞}

def Independent (T : Tower m n 10 0 R) (i : ℕ) : Prop :=
  ∀ a ∈ Rt T (i+1), Sec72.Free (Rt T (i+1)) 10 a

theorem raw (T : Tower m n 10 0 R)
    (h3 : T.IH3At (i+1)) (ind : Independent T i)
    {b U : Wd m} (hb : b ∈ Rt T (i+1)) (hU : FracPower b U)
    {K : ℕ} (len : U.length ≤ K*b.length) :
    score (Rt T (i+1)) U ≤ K-9 := by
  let D : Roots (Fin m × Bool) := ⟨Rt T (i+1),rt_prim T h3,rt_rot T h3,ind⟩
  rcases raw_estimate D hb hU with z|s
  · exact z.trans_le (Nat.zero_le _)
  have h := Nat.le_of_mul_le_mul_right (s.trans len) (rt_prim T h3 _ hb).length_pos
  change score (Rt T (i+1)) U + 9 ≤ K at h
  omega

#print axioms cut
#print axioms raw
end Burnside253.Pack10

namespace Burnside253.Pack10
open BurnsideOdd BurnsideOdd.S72 Geometry Windows
theorem raw_strict {m n i : ℕ} {R : ℕ∞} (T : Tower m n 10 0 R)
    (h3 : T.IH3At (i+1)) (ind : Independent T i)
    {b U : Wd m} (hb : b ∈ Rt T (i+1)) (hU : FracPower b U)
    {K : ℕ} (len : U.length < K*b.length) :
    score (Rt T (i+1)) U ≤ K-10 := by
  let D : Roots (Fin m × Bool) := ⟨Rt T (i+1),rt_prim T h3,rt_rot T h3,ind⟩
  rcases raw_estimate D hb hU with z|s
  · exact z.trans_le (Nat.zero_le _)
  have h := Nat.lt_of_mul_lt_mul_right (s.trans_lt len)
  change score (Rt T (i+1)) U + 9 < K at h
  omega
end Burnside253.Pack10
end

-- Burnside253/Root
section
-- SPDX-License-Identifier: GPL-3.0-only
-- December 2026. The selected root list suffices for the energy bound.



namespace Burnside253
open BurnsideOdd BurnsideOdd.S72 Packing

variable {m n i : ℕ} {R R' : ℕ∞} {T : TowerFull m n 10 0 R}

/-- The current-rank overlap needed for the line lemma follows directly
from the root list, independently of the new canonical map. -/
theorem RootOverlap.ofSelection (U : Tower m n 10 0 R')
    (hn : 1 ≤ n) (hnew : U.Rel (i+1) = Selection.nextRel T i) :
    RootOverlap U i := by
  intro x y c hx hy px py hne hle
  change (List.replicate n x).flatten ∈ U.Rel (i+1) at hx
  change (List.replicate n y).flatten ∈ U.Rel (i+1) at hy
  rw [hnew, Selection.root_iff hn] at hx hy
  have h := (Selection.same_overlap hx hy hne hle px py).1
  exact Nat.lt_of_lt_of_le h (Nat.min_le_left _ _)

/-- The actual estimate for a selected root, with IH 3 and the required
piece of IH 5 discharged by the selection rule. -/
theorem line_bound_selected (U : Tower m n 10 0 R') (hn : 110 ≤ n)
    (hi : (i : ℕ∞) ≤ R) (hi' : (i : ℕ∞) ≤ R')
    (hold : ∀ j, j ≤ i → U.Rel j = T.Rel j)
    (hnew : U.Rel (i+1) = Selection.nextRel T i)
    (h7 : U.H7) (h12 : U.H12 0)
    (h9 : ∀ A u, A ∈ U.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ U.N i)
    {b A : Wd m} {k : ℕ} (hb : b ∈ Rt U (i+1)) (hk : 31 ≤ k)
    (hA : A ∈ U.Can i) (hin : (List.replicate k b).flatten <:+: A) :
    score (Rt U (i+1)) (U.can i (List.replicate k b).flatten) ≤ k-20 :=
  line_bound U hn h7 h12 hi' (Selection.next_ih3 U (by omega) hi hold hnew)
    h9 (RootOverlap.ofSelection U (by omega) hnew) hb hk hA hin

end Burnside253
end

-- Burnside253/First/Stage
section
-- Adapted in December 2026 from the Burnside367 rank-one construction. GPL-3.0-only.


/-!
Local form of the rank construction. Adapted from BurnsideOdd.Induction,
Prop719, Prop719Act, LowRankB (M. Matveeva, GPL-3.0-only).
Only the rank prefix through IH 12 is built here. No IH 13 at the new rank.
-/
namespace Burnside253.Stage
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S71d
variable {m n τ k : ℕ}

structure Canonical (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m) : Prop where
  relSpec : (setData T D).toTower.RelSpecAt (k + 1)
  can_ext : ∀ A, D.can A = D.can (T.can k A)
  ih1 : D.Can = D.can '' T.Can k
  ih2 : D.Can ⊆ T.Can k
  ih4 : ∀ A, A ∈ T.Can k →
    (∀ a u : Wd m, (List.replicate n a).flatten ∈ D.Rel → FracPower a u → u <:+: A →
      2 * u.length + (10 * τ + 4) * a.length ≤ n * a.length) → A ∈ D.Can
  ih6 : ∀ A, A ∈ D.Can → D.can A = A
  ih7 : ∀ A, D.can (FreeGroup.invRev A) = FreeGroup.invRev (D.can A)
  ih8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
    D.can A = D.can B
  ih9 : ∀ A u, A ∈ D.Can → u <:+: A → u ≠ [] →
    FreeGroup.mk u ∉ relN (setData T D).Rel (k + 1)

structure Through12 (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m) : Prop
    extends Canonical T D where
  ih10 : ∀ A B, A ∈ D.Can → B ∈ D.Can →
    (D.dec A B).Holds n τ 0 (setData T D).Rel D.can (k + 1) A B
  ih10_succ : ∀ A B, A ∈ D.Can → B ∈ D.Can → (D.dec A B).Refines (T.dec k A B)
  ih11 : ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
    (∀ j, j ≤ k + 1 → (List.replicate n A).flatten ∉ (setData T D).Rel j) →
    L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ D.Can →
    L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ D.Can →
    ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ D.Can
  ih12 : ∀ (A A₁ : Wd m), A ∈ D.Can → A₁ <+: A →
    ∃ A₁' D₁ D₃ : Wd m, CanTriAt n τ (setData T D).Rel (k + 1) (k + 1) D₁ [] D₃ ∧
      A₁ = A₁' ++ D₁ ∧ D.can A₁ = A₁' ++ D₃

theorem throughQ (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m)
    (Qm : Wd m → Prop) (hQ : ∀ u v, Qm u → v <:+: u → Qm v)
    (hQF : ∀ u, Qm u → Fr T D u) (hT : T.toTower.RelSpecUpTo k)
    (relSpec : (setData T D).toTower.RelSpecAt (k + 1))
    (can_ext : ∀ A, D.can A = D.can (T.can k A))
    (ih1 : D.Can = D.can '' T.Can k) (ih2 : D.Can ⊆ T.Can k)
    (ih4 : ∀ A, A ∈ T.Can k →
      (∀ a u : Wd m, (List.replicate n a).flatten ∈ D.Rel → FracPower a u → u <:+: A →
        2 * u.length + (10 * τ + 4) * a.length ≤ n * a.length) → A ∈ D.Can)
    (ih6 : ∀ A, A ∈ D.Can → D.can A = A)
    (ih7 : ∀ A, D.can (FreeGroup.invRev A) = FreeGroup.invRev (D.can A))
    (ih8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
      D.can A = D.can B)
    (ih9 : ∀ A u, A ∈ D.Can → u <:+: A → u ≠ [] →
      FreeGroup.mk u ∉ relN (setData T D).Rel (k + 1))
    (ih11 : ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
      (∀ j, j ≤ k + 1 → (List.replicate n A).flatten ∉ (setData T D).Rel j) →
      L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ D.Can →
      L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ D.Can →
      ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ D.Can)
    (tail : Ind12.TailFree T D) (HQ : Dec719 T D Qm) (hE : SidesQ T D Qm)
    (HX : ExtraLetterWith T D Qm) :
    Through12 T (withDecQ T D Qm) ∧
      ∀ A B, A ∈ D.Can → B ∈ D.Can →
        Qm ((withDecQ T D Qm).dec A B).D₁ ∧ Qm ((withDecQ T D Qm).dec A B).D₂ := by
  have hg := fun A B (hA : A ∈ D.Can) (hB : B ∈ D.Can) =>
    selDecQ_good T D Qm hQ hQF can_ext ih1 ih2 ih6 ih7 ih8 HQ hE HX hA hB
  have hMid : ∀ A B, A ∈ (withDecQ T D Qm).Can → B ∈ (withDecQ T D Qm).Can →
      ((withDecQ T D Qm).dec A B).Holds n τ 0 (setData T (withDecQ T D Qm)).Rel
        (withDecQ T D Qm).can (k + 1) A B := fun A B hA hB => (hg A B hA hB).1.1
  have hrs : Through12 T (withDecQ T D Qm) :=
    { relSpec := relSpec
      can_ext := can_ext
      ih1 := ih1
      ih2 := ih2
      ih4 := ih4
      ih6 := ih6
      ih7 := ih7
      ih8 := ih8
      ih9 := ih9
      ih10 := hMid
      ih10_succ := fun A B hA hB => (hg A B hA hB).1.2
      ih11 := ih11
      ih12 := Ind12.ih12_of_others T hT (withDecQ T D Qm) can_ext ih1 ih6 ih8 ih9 hMid tail }
  exact ⟨hrs, fun A B hA hB => (hg A B hA hB).2⟩

end Burnside253.Stage
end

-- Burnside253/RepeatSubword
section
-- Ported from Burnside367, changed Dec 2026. GPL-3.0-only. See CHANGES.md.


/-!
# Canonicalizing a subword, §12.2 (17.D)

Adapted for the integer potential from M. Matveeva, BurnsideOdd/Section72l.lean,
`RepeatSubword_cancel_common'` and `can_sub_split`, commit 45336ab361e6a1723b88e46ee911ce49f8bb3781.
GPL-3.0-only. The equalities for the words are kept, but the estimates use only
the two costs for a cut, monotonicity, and vanishing on words free of 10th powers.
No axiom about canonicalization at the next rank is assumed.
-/

namespace Burnside253.Pack10

open BurnsideOdd BurnsideOdd.S72

variable {m n : ℕ} {R : ℕ∞}


def Pair10 (L : Set (Wd m)) (W : Wd m) : Prop :=
  ∃ X Y, Sec72.Free L 10 X ∧ Sec72.Free L 10 Y ∧ W <:+: X ++ Y

private theorem joined {L : Set (Wd m)} {U V : Wd m}
    (a : Sec72.Free L 10 U) (b : Sec72.Free L 10 V) : Pair10 L (U++V) :=
  ⟨U,V,a,b,List.infix_rfl⟩

private theorem trim {L : Set (Wd m)} {U V : Wd m}
    (a : Pair10 L U) (b : V <:+: U) : Pair10 L V := by
  obtain ⟨X,Y,h,k,t⟩ := a
  exact ⟨X,Y,h,k,b.trans t⟩

private theorem together {L : Set (Wd m)} (rot : ∀ a ∈ L, ∀ k, a.rotate k ∈ L)
    {E F : Wd m} (e : Pair10 L E) (f : Pair10 L F) : score L (E ++ F) ≤ 30 := by
  obtain ⟨X,Y,x,y,sub⟩ := e
  obtain ⟨Z,W,z,w,t⟩ := f
  have ef : score L E ≤ 10 := by
    apply (mono L sub).trans
    have a := right (X:=X) rot y
    rw [zero rot (by decide) x] at a
    exact a
  obtain ⟨U,V,rfl,hu,hv⟩ := infix_append_split t
  have aa := right (X:=E) rot (free_infix z hu)
  have bb := right (X:=E++U) rot (free_infix w hv)
  rw [← List.append_assoc]
  omega

private theorem RepeatSubword_cancel_common' {X₀ Y₀ W A' G₁ Z G₂ B' : Wd m}
    (hX : X₀ ++ FreeGroup.invRev W = A' ++ G₁ ++ Z)
    (hY : W ++ Y₀ = FreeGroup.invRev Z ++ G₂ ++ B')
    (hred : FreeGroup.reduce ((X₀ ++ FreeGroup.invRev W) ++ (W ++ Y₀)) =
      (A' ++ G₁) ++ (G₂ ++ B')) :
    A' ++ G₁ <+: X₀ ∧ G₂ ++ B' <:+ Y₀ := by
  have hmk : FreeGroup.mk ((X₀ ++ FreeGroup.invRev W) ++ (W ++ Y₀)) =
      FreeGroup.mk (X₀ ++ Y₀) := by
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  have hr : FreeGroup.reduce ((X₀ ++ FreeGroup.invRev W) ++ (W ++ Y₀)) =
      FreeGroup.reduce (X₀ ++ Y₀) := by
    rw [← FreeGroup.toWord_mk, hmk, FreeGroup.toWord_mk]
  have hle : (FreeGroup.reduce (X₀ ++ Y₀)).length ≤ (X₀ ++ Y₀).length :=
    (FreeGroup.Red.sublist FreeGroup.reduce.red).length_le
  rw [hr] at hred
  have l1 := congrArg List.length hred
  have l2 := congrArg List.length hX
  have l3 := congrArg List.length hY
  simp only [List.length_append, FreeGroup.invRev_length] at l1 l2 l3 hle
  have hWZ : W.length ≤ Z.length := by omega
  have hs1 : FreeGroup.invRev W <:+ A' ++ G₁ ++ Z := by rw [← hX]; exact List.suffix_append _ _
  have hs2 : Z <:+ A' ++ G₁ ++ Z := List.suffix_append _ _
  have hs : FreeGroup.invRev W <:+ Z :=
    List.suffix_of_suffix_length_le hs1 hs2 (by rw [FreeGroup.invRev_length]; exact hWZ)
  obtain ⟨Z₀, hZ₀⟩ := hs
  constructor
  · refine ⟨Z₀, ?_⟩
    rw [← hZ₀, ← List.append_assoc] at hX
    exact (List.append_cancel_right hX).symm
  · refine ⟨FreeGroup.invRev Z₀, ?_⟩
    rw [← hZ₀, FreeGroup.invRev_append, FreeGroup.invRev_invRev] at hY
    simp only [List.append_assoc] at hY
    have := List.append_cancel_left hY
    exact this.symm

/-- The estimate for any infix, including a word wholly swallowed by
the input triangle. The latter case requires cancellation of a common
prefix and a decomposition into two pairs of short words. -/

theorem subword (T : Tower m n 10 0 R) (h7 : T.H7) (h12 : T.H12 0) {i : ℕ}
    (hi : (i : ℕ∞) ≤ R) (h3 : T.IH3At (i + 1))
    {A U : Wd m} (hA : A ∈ T.Can i) (hin : U <:+: A) :
    score (Rt T (i+1)) (T.can i U) ≤ max 30 (score (Rt T (i+1)) U + 20) := by
  let φ := score (Rt T (i+1))
  change φ _ ≤ max 30 (φ U + 20)
  have rot := rt_rot T h3
  obtain ⟨L, Rr, he'⟩ := hin
  have he := he'.symm
  have hS : T.SideFree i := T.sideFree_zero i h3
  have sh : ∀ {D : Wd m}, T.Free i D → Sec72.Free (Rt T (i + 1)) 10 D :=
    fun hD => (tfree_iff T i _).mp hD

  have pairs : ∀ {E F : Wd m}, Pair10 (Rt T (i + 1)) E →
      Pair10 (Rt T (i + 1)) F → φ (E ++ F) ≤ max 30 (φ U + 20) := by
    intro E F hE hF
    exact le_trans (together rot hE hF) (le_max_left ..)
  obtain ⟨P₁, D₁, D₃, triD, e1, e2⟩ := h12 i hi A (L ++ U) hA ⟨Rr, he.symm⟩
  obtain ⟨fD₁, -, fD₃⟩ := hS D₁ [] D₃ triD
  rcases List.append_eq_append_iff.mp e1 with ⟨U₁, hP, hU'⟩ | ⟨c', hL, hD⟩
  ·
    have hmem : L ++ (U₁ ++ D₃) ∈ T.Can i := by
      have := T.can_mem i hi (L ++ U)
      rw [e2, hP, List.append_assoc] at this
      exact this
    obtain ⟨E₂, E₃, S'', triE, f1, f2⟩ := T.ih12_suffix h7 h12 (i := i)
      (by rw [Nat.add_zero]; exact hi) hmem (List.suffix_append _ _)
    obtain ⟨-, -, fE₃⟩ := hS [] E₂ E₃ triE
    have hc : T.can i U = T.can i (U₁ ++ D₃) := by
      apply (T.cls_eq_iff hi).mp
      have ht := T.triAt_cls triD
      rw [T.cls_nil, mul_one] at ht
      rw [hU', T.cls_append, T.cls_append, ht]
    rcases List.append_eq_append_iff.mp f1 with ⟨a', -, hD₃⟩ | ⟨c', hU₁, hV⟩
    · have hS' : Sec72.Free (Rt T (i + 1)) 10 S'' :=
        free_infix (sh fD₃) ⟨a', [], by rw [hD₃, List.append_nil]⟩
      rw [hc,f2]
      have a := right (X:=E₃) rot hS'
      rw [zero rot (by decide) (sh fE₃)] at a
      exact a.trans (by omega)
    · have hc' : c' <:+: U := ⟨E₂, D₁, by rw [hU', hU₁]⟩
      have b₁ := left (Y:=c' ++ D₃) rot (sh fE₃)
      have b₂ := right (X:=c') rot (sh fD₃)
      have b₃ := mono (Rt T (i+1)) hc'
      rw [hc, f2, hV]
      unfold φ
      omega
  ·
    obtain ⟨L₁, F₁, F₃, triF, g1, g2⟩ :=
      h12 i hi A L hA ⟨U ++ Rr, by rw [he, List.append_assoc]⟩
    obtain ⟨fF₁, -, fF₃⟩ := hS F₁ [] F₃ triF
    have hXm : FreeGroup.invRev (T.can i L) ∈ T.Can i :=
      T.invRev_mem_can h7 hi (T.can_mem i hi L)
    have hYm : T.can i (L ++ U) ∈ T.Can i := T.can_mem i hi _
    set d := T.dec i (FreeGroup.invRev (T.can i L)) (T.can i (L ++ U)) with hd
    obtain ⟨triG, hX', hY', hred, hcan⟩ := T.ih10 i hi _ _ hXm hYm
    obtain ⟨-, -, fG₃⟩ := hS _ _ _ triG
    have hc : T.can i U = T.can i (FreeGroup.invRev (T.can i L) ++ T.can i (L ++ U)) := by
      apply (T.cls_eq_iff hi).mp
      rw [T.cls_append, T.cls_invRev, T.cls_can hi, T.cls_can hi, T.cls_append]
      group
    have hL₁ : L₁ <+: L := ⟨F₁, g1.symm⟩
    have hP₁ : P₁ <+: L := ⟨c', hL.symm⟩
    rcases le_total L₁.length P₁.length with hl | hl
    · obtain ⟨Q, hQ⟩ := List.prefix_of_prefix_length_le hL₁ hP₁ hl
      have hF : F₁ = Q ++ c' := by
        have : L₁ ++ F₁ = L₁ ++ (Q ++ c') := by rw [← g1, hL, ← hQ, List.append_assoc]
        exact List.append_cancel_left this
      have sQ : Sec72.Free (Rt T (i + 1)) 10 Q :=
        free_infix (sh fF₁) ⟨[], c', by rw [hF, List.nil_append]⟩
      have hXe : FreeGroup.invRev (T.can i L) = FreeGroup.invRev F₃ ++ FreeGroup.invRev L₁ := by
        rw [g2, FreeGroup.invRev_append]
      have hYe : T.can i (L ++ U) = L₁ ++ (Q ++ D₃) := by rw [e2, ← hQ, List.append_assoc]
      obtain ⟨h1, h2⟩ := RepeatSubword_cancel_common' (X₀ := FreeGroup.invRev F₃) (W := L₁) (Y₀ := Q ++ D₃)
        (hXe.symm.trans hX') (hYe.symm.trans hY') (by rw [← hXe, ← hYe]; exact hred)
      have sA : Sec72.Free (Rt T (i + 1)) 10 d.A' :=
        free_infix (free_invRev (rt_inv T h3) (sh fF₃)) ((List.prefix_append _ _).trans h1).isInfix
      rw [hc, hcan]
      exact pairs (joined sA (sh fG₃))
        (trim (joined sQ (sh fD₃)) ((List.suffix_append _ _).trans h2).isInfix)
    · obtain ⟨Q', hQ'⟩ := List.prefix_of_prefix_length_le hP₁ hL₁ hl
      have hc' : c' = Q' ++ F₁ := by
        have : P₁ ++ c' = P₁ ++ (Q' ++ F₁) := by rw [← hL, g1, ← hQ', List.append_assoc]
        exact List.append_cancel_left this
      have sQ' : Sec72.Free (Rt T (i + 1)) 10 Q' :=
        free_infix (sh fD₁) ⟨[], F₁ ++ U, by rw [hD, hc']; simp⟩
      have hXe : FreeGroup.invRev (T.can i L) =
          (FreeGroup.invRev F₃ ++ FreeGroup.invRev Q') ++ FreeGroup.invRev P₁ := by
        rw [g2, ← hQ', FreeGroup.invRev_append, FreeGroup.invRev_append, List.append_assoc]
      have hYe : T.can i (L ++ U) = P₁ ++ D₃ := e2
      obtain ⟨h1, h2⟩ := RepeatSubword_cancel_common' (X₀ := FreeGroup.invRev F₃ ++ FreeGroup.invRev Q')
        (W := P₁) (Y₀ := D₃)
        (hXe.symm.trans hX') (hYe.symm.trans hY') (by rw [← hXe, ← hYe]; exact hred)
      have s2 := joined (free_invRev (rt_inv T h3) (sh fF₃))
        (free_invRev (rt_inv T h3) sQ')
      rw [hc, hcan, List.append_assoc]
      exact pairs (trim s2 ((List.prefix_append _ _).trans h1).isInfix)
        (joined (sh fG₃) (free_infix (sh fD₃) ((List.suffix_append _ _).trans h2).isInfix))

end Burnside253.Pack10
end

-- Burnside253/Wrap
section
namespace Burnside253
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c Packing

variable {m n : ℕ} {R : ℕ∞} {i : ℕ} (T : Tower m n 10 0 R)

/-- If k periods do not fit into a single rotation, less than one is missing. -/
theorem rotation_cases (h3 : T.IH3At (i+1)) {A a U : Wd m} {k N : ℕ}
    (hn : FreeGroup.mk A ^ n ∉ relN T.Rel (i+1)) (ha : a ∈ Rt T (i+1))
    (hf : FracPower a U) (hu : U <:+: (List.replicate N A).flatten)
    (hl : k*a.length < U.length) :
    ∃ q b, b ∈ Rt T (i+1) ∧
      ((List.replicate k b).flatten <+: A.rotate q ∨
        (A.rotate q <+: (List.replicate k b).flatten ∧
        (k-1)*b.length ≤ (A.rotate q).length)) := by
  have p := rt_prim T h3 _ ha
  have len : U.length < A.length + a.length := by
    by_contra! h
    obtain ⟨c,s,e⟩ := fw_power p (ne_nil_of_pow_not_mem hn) hf hu h
    apply hn
    rw [e]
    exact pow_mem_of_root le_rfl (rt_rot T h3 _ ha c)
  obtain ⟨j,hj⟩ := S44.rot_pow_prefix p.length_pos hf (k := k) hl.le
  let P := (List.replicate k (a.rotate j)).flatten
  have lp : P.length = k*a.length := by
    unfold P
    rw [length_flatten_replicate, List.length_rotate]
  have ht := (List.take_prefix A.length P).isInfix.trans (hj.isInfix.trans hu)
  obtain ⟨q,hq⟩ := Sec72.prefix_rotate_of_infix_pow ht (by rw [List.length_take]; omega)
  refine ⟨q, _, rt_rot T h3 _ ha j, ?_⟩
  rcases le_total P.length A.length with h|h
  · rw [List.take_of_length_le h] at hq
    exact .inl hq
  · right
    have e := hq.eq_of_length (by rw [List.length_take, List.length_rotate]; omega)
    refine ⟨?_, ?_⟩
    · rw [← e]; exact List.take_prefix _ _
    · rw [List.length_rotate, List.length_rotate, Nat.sub_mul, one_mul]
      omega

def RawLine (i : ℕ) : Prop :=
  ∀ {b : Wd m}, b ∈ Rt T (i+1) → ∀ k,
    score (Rt T (i+1)) (List.replicate k b).flatten ≤ k-20

/-- In the wrapping case only the complementary suffix is needed. -/
theorem wrap_turn (h7 : T.H7) (h12 : T.H12 0) (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i+1)) (raw : RawLine T i)
    {Y A b : Wd m} {q d k : ℕ} (hk : k + d = n) (hd : 31 ≤ d) (gap : 82 + d < k)
    (hc : A ∈ T.Cycl i) (hb : b ∈ Rt T (i+1))
    (he : A.rotate q <+: (List.replicate k b).flatten)
    (hlo : (k-1)*b.length ≤ (A.rotate q).length)
    (hbd : score (Rt T (i+1)) (A.rotate q) ≤ score (Rt T (i+1)) (T.can i Y) + 31) :
    ∃ W, Conj (relN T.Rel (i+1)) (A.rotate q) W ∧
      score (Rt T (i+1)) (T.can i W) + (k-d-82) ≤ score (Rt T (i+1)) (T.can i Y) := by
  let L := Rt T (i+1)
  have pref : (List.replicate (k-1) b).flatten <+: A.rotate q :=
    List.prefix_of_prefix_length_le (S41.pow_prefix_pow b (by omega : k-1 ≤ k)) he
      (by rw [length_flatten_replicate]; exact hlo)
  have hp := (rt_prim T h3 _ hb).length_pos
  have e1 : k-1-20 ≤ score L (A.rotate q) :=
    (Earn.block hb hp (show FracPower b (List.replicate (k-1) b).flatten from
      ⟨k-1, List.infix_refl _⟩) (k := k-1-20)
      (by rw [length_flatten_replicate, Nat.sub_add_cancel (by omega)])).le.trans
        (Packing.mono _ pref.isInfix)
  obtain ⟨V,hV⟩ := he.trans (S41.pow_prefix_pow b (by omega : k ≤ n))
  have s : V <:+ (List.replicate (d+1) b).flatten := by
    have s1 : V <:+ (List.replicate n b).flatten := ⟨_, hV⟩
    have s2 : (List.replicate (d+1) b).flatten <:+ (List.replicate n b).flatten :=
      ⟨(List.replicate (k-1) b).flatten, by rw [← flatten_replicate_add, show k-1+(d+1)=n by omega]⟩
    have h := congrArg List.length hV
    rw [List.length_append, length_flatten_replicate] at h
    have hm : n*b.length = (k-1)*b.length + (d+1)*b.length := by
      rw [← Nat.add_mul, show k-1+(d+1)=n by omega]
    exact List.suffix_of_suffix_length_le s1 s2 (by rw [length_flatten_replicate]; omega)
  have hin := s.isInfix.trans (S41.pow_prefix_pow b (by omega : d+1 ≤ k-1)).isInfix
  have hv := S41.infix_invRev s.isInfix
  rw [S41.invRev_pow] at hv
  have e2 := (Packing.mono L hv).trans (raw (rt_inv T h3 _ hb) (d+1))
  obtain ⟨l,r,hA⟩ := cycl_witness T hc
  have hsq : A ++ A <:+: l ++ (List.replicate 10 A).flatten ++ r := by
    rw [← S41.pow_two]
    exact (S41.pow_prefix_pow A (by decide : 2 ≤ 10)).isInfix.trans ⟨l,r,rfl⟩
  have hsub := S41.infix_invRev (hin.trans (pref.isInfix.trans ((rotate_infix_sq A q).trans hsq)))
  have rot := rt_rot T h3
  have e3 := subword_bound T h7 h12 hi h3 (score L) (mono _) (two_sides rot)
    (fun h => Packing.left rot h) (fun h => Packing.right rot h)
    (fun h => Packing.zero rot le_rfl h) (T.invRev_mem_can h7 hi hA) hsub
  refine ⟨FreeGroup.invRev V, ?_, ?_⟩
  · simpa only [List.append_nil] using turn_conj T hb hV []
  · change score L (A.rotate q) ≤ score L (T.can i Y) + 31 at hbd
    change score L (T.can i (FreeGroup.invRev V)) + (k-d-82) ≤ score L (T.can i Y)
    omega


end Burnside253
end

-- Burnside253/Cyclic
section
-- Adapted from Burnside367.Descent and Powers, Dec 2026. GPL-3.0-only.




namespace Burnside253
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c Packing
variable {m n i k d : ℕ} {R : ℕ∞} (T : Tower m n 10 0 R)

/-- Only the old IH13 is used. No new-rank canonical form is required. -/
theorem short_period (hn : 110 ≤ n) (hk : k + d = n) (hd : 31 ≤ d) (gap : 82 + d < k)
    (h7 : T.H7) (h12 : T.H12 0) (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i+1))
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (h5 : RootOverlap T i)
    (old : IH13At T i) : ShortPeriod T i k := by
  classical
  intro X hX
  let f (Y : Wd m) := score (Rt T (i+1)) (T.can i Y)
  let P (k : ℕ) := ∃ Y, Conj (relN T.Rel (i+1)) X Y ∧ f Y = k
  have ex : ∃ k, P k := ⟨_,X,conj_refl' X,rfl⟩
  obtain ⟨Y,hXY,hy⟩ := Nat.find_spec ex
  have hY : FreeGroup.mk Y ^ n ∉ relN T.Rel (i+1) := fun h => hX (conj_pow_mem hXY h)
  have hYi : FreeGroup.mk Y ^ n ∉ relN T.Rel i :=
    fun h => hY (T.N_mono (Nat.le_succ i) h)
  obtain ⟨j₀,M,W,Z,A,hj₀,hcan,ha⟩ := old Y hYi
  have hYA := conj_mono (T.N_mono (Nat.le_succ i)) (show Conj (relN T.Rel i) Y A from ha)
  have hAn : FreeGroup.mk A ^ n ∉ relN T.Rel (i+1) := fun h => hY (conj_pow_mem hYA h)
  have hc := cycl_of_ihUpper T hi hj₀ hcan (fun h => hAn (T.N_mono (Nat.le_succ i) h))
  have hXA := conj_trans hXY hYA
  refine ⟨A,hc,hXA,?_⟩
  intro N a u hu hf hin
  by_contra! bad
  obtain ⟨q,b,hb,hcase⟩ := rotation_cases T h3 hAn hu hf hin bad
  have hshape : ∀ j, M ≤ j → T.can i (List.replicate j Y).flatten =
      (W ++ (List.replicate (M-j₀) A).flatten) ++ (List.replicate (j-M) A).flatten ++ Z := by
    intro j hj
    rw [hcan j hj, show j-j₀ = (M-j₀)+(j-M) by omega, flatten_replicate_add]
    simp only [List.append_assoc]

  have est := period_estimate T hn hi h3 hshape q
  have line : NormalLine T i := fun hb hk hA hin => line_bound T hn h7 h12 hi h3 h9 h5 hb hk hA hin
  have raw : RawLine T i := fun hb t => raw_bound T hn h3 h5 hb t
  have nextWord : ∃ W, Conj (relN T.Rel (i+1)) (A.rotate q) W ∧
      f W + (k-d-82) ≤ f Y := by
    rcases hcase with ⟨B,he⟩ | ⟨he,hl⟩
    · exact full_turn T h7 h12 hi h3 line hk hd gap hc hb he est
    · exact wrap_turn T h7 h12 hi h3 raw hk hd gap hc hb he hl est
  obtain ⟨D, hD, drop⟩ := nextWord
  have hXD := conj_trans (conj_trans hXA (conj_rot A q)) hD
  have how := Nat.find_min' ex (show P (f D) from ⟨D,hXD,rfl⟩)
  omega

/-- The two-row identity for old canonical words in the stated domain. -/
def TwoRows (i w : ℕ) : Prop :=
  ∀ (a L U : Wd m), Primitive a → FreeGroup.mk a ^ n ∉ relN T.Rel (i+1) →
    (∀ N, 10 ≤ N → L ++ (List.replicate N a).flatten ++ U ∈ T.Can i ∧
      Bounded T (i+1) w (L ++ (List.replicate N a).flatten ++ U)) →
    ∃ (P P' : Wd m) (Q : ℕ → Wd m) (s : ℕ), 10 ≤ s ∧ ∀ M, s ≤ M →
      T.can (i+1) (L ++ (List.replicate M a).flatten ++ U) = P ++ Q M ∧
      T.can (i+1) (L ++ (List.replicate (M+1) a).flatten ++ U) = P' ++ Q M

theorem lift_rows (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (hk : 32 ≤ k) (rows : TwoRows T i (k+10))
    (a : Wd m) (ha : Primitive a) (hne : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (hw : ∃ W ∈ T.Can i, (List.replicate 10 a).flatten <:+: W)
    (hbd : ∀ N, Bounded T (i+1) k (List.replicate N a).flatten) :
    ∃ (P P' : Wd m) (Q : ℕ → Wd m) (M₀ : ℕ), ∀ M, M₀ ≤ M →
      T.can (i+1) (List.replicate M a).flatten = P ++ Q M ∧
      T.can (i+1) (List.replicate (M+1) a).flatten = P' ++ Q M := by
  obtain ⟨L,U,h⟩ := controlled_ends T h7 h11 h12 hi ha hne hw hk hbd
  obtain ⟨P,P',Q,s,hs,hrow⟩ := rows a L U ha hne (fun j hj => (h j hj).2)
  refine ⟨P,P',fun M => Q (M-20),s+20,?_⟩
  intro M hM
  have red (j : ℕ) (hj : 10 ≤ j) :
      T.can (i+1) (List.replicate (j+20) a).flatten =
      T.can (i+1) (L ++ (List.replicate j a).flatten ++ U) := by
    rw [T.can_succ i hi, (h j hj).1]
  have h1 := red (M-20) (by omega)
  have h2 := red (M-20+1) (by omega)
  rw [show M-20+20=M by omega] at h1
  rw [show M-20+1+20=M+1 by omega] at h2
  rw [h1,h2]
  exact hrow _ (by omega)

theorem ih13_of_rows (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (hk' : 32 ≤ k)
    (desc : ShortPeriod T i k) (rows : TwoRows T i (k+10)) : IH13At T (i+1) := by
  have pairs := lift_rows T h7 h11 h12 hi hk' rows
  intro X hX
  obtain ⟨B, hc, hXB, hb⟩ := desc X hX
  have hB : FreeGroup.mk B ^ n ∉ relN T.Rel (i+1) :=
    fun h => hX (conj_pow_mem hXB h)
  obtain ⟨a, k, ha, hk, hka, hne, hw, hbd⟩ := bounded_root T hc hB hb
  obtain ⟨P, P', Q, M₀, hp⟩ := pairs a ha hne hw hbd
  obtain ⟨Y, -, -, hshape, hcon⟩ := canonical_powers_of_suffix T hi hne hp
  have hAY : Conj (relN T.Rel (i+1)) a Y := by
    refine ⟨(FreeGroup.mk P)⁻¹, ?_⟩
    rw [inv_inv]
    exact hcon
  have hBY : Conj (relN T.Rel (i+1)) B (List.replicate k Y).flatten := by
    rw [hka]
    exact conj_pow' hAY k
  have hXY := conj_trans hXB hBY
  have hY : FreeGroup.mk (List.replicate k Y).flatten ^ n ∉ relN T.Rel (i+1) :=
    fun h => hX (conj_pow_mem hXY h)
  obtain ⟨L', he⟩ := shape_along_multiples (T.can (i+1)) le_rfl hshape hk
  rw [← hka] at he
  obtain ⟨γ, W, Z, hcan⟩ := shape_of_conj T h7 h11 h12 hi he hY hXB
  exact ⟨γ, γ, W, Z, _, le_rfl, hcan, hXY⟩


end Burnside253
end

-- Burnside253/First/NF
section
-- Adapted in December 2026 from the Burnside367 rank-one construction. GPL-3.0-only.
/-
SPDX-License-Identifier: GPL-3.0-only
Derived from M. Matveeva, BurnsideOdd/LowRank.lean and LowRankB.lean,
45336ab361e6a1723b88e46ee911ce49f8bb3781. Independent of the large-n interface.
-/


namespace Burnside253.First
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S71d
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
variable {m : ℕ}

abbrev li (c : Fin m × Bool) : Fin m × Bool := (c.1, !c.2)

theorem li_ne (c : Fin m × Bool) : li c ≠ c := by
  obtain ⟨x, b⟩ := c
  cases b <;> simp [li]

theorem li_li (c : Fin m × Bool) : li (li c) = c := by
  obtain ⟨x, b⟩ := c
  simp [li]

def NF (n : ℕ) (A : Wd m) : Prop :=
  FreeGroup.IsReduced A ∧ ∀ (c : Fin m × Bool) (k : ℕ), List.replicate k c <:+: A → 2 * k < n

theorem NF.infix {n : ℕ} {A B : Wd m} (h : NF n A) (hB : B <:+: A) : NF n B :=
  ⟨FreeGroup.IsReduced.infix h.1 hB, fun c k hk => h.2 c k (hk.trans hB)⟩

theorem nf_nil {n : ℕ} (hn : 0 < n) : NF n ([] : Wd m) := by
  refine ⟨FreeGroup.IsReduced.nil, fun c k hk => ?_⟩
  have := hk.length_le
  simp at this
  omega

theorem eq_of_mem_rep {c e : Fin m × Bool} {k : ℕ} (h : e ∈ List.replicate k c) : e = c :=
  List.eq_of_mem_replicate h

theorem rep_le_one {L : Wd m} (h : List.IsChain (fun a b : Fin m × Bool => a.1 ≠ b.1) L)
    {c : Fin m × Bool} {k : ℕ} (hk : List.replicate k c <:+: L) : k ≤ 1 := by
  by_contra hk1
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hi : [c, c] <:+: L := by
    refine List.IsInfix.trans ?_ hk
    exact ⟨[], List.replicate j c, by simp [List.replicate_succ]⟩
  have := (h.infix hi)
  rw [List.isChain_cons_cons] at this
  exact this.1 rfl

theorem isReduced_of_chain {L : Wd m} (h : List.IsChain (fun a b : Fin m × Bool => a.1 ≠ b.1) L) :
    FreeGroup.IsReduced L :=
  h.imp fun _ _ hab e => absurd e hab

theorem nf_of_chain {n : ℕ} (hn : 3 ≤ n) {L : Wd m}
    (h : List.IsChain (fun a b : Fin m × Bool => a.1 ≠ b.1) L) : NF n L :=
  ⟨isReduced_of_chain h, fun c k hk => by have := rep_le_one h hk; omega⟩

theorem isReduced_rep (k : ℕ) (c : Fin m × Bool) : FreeGroup.IsReduced (List.replicate k c) :=
  List.isChain_replicate_of_rel k (fun _ => rfl)

theorem nf_rep {n k : ℕ} (c : Fin m × Bool) (hk : 2 * k < n) : NF n (List.replicate k c) := by
  refine ⟨isReduced_rep k c, fun e j hj => ?_⟩
  have := hj.length_le
  simp at this
  omega

theorem NF.append {n : ℕ} {X Y : Wd m} (hX : NF n X) (hY : NF n Y)
    (hj : ∀ a ∈ X.getLast?, ∀ b ∈ Y.head?, a.1 ≠ b.1) : NF n (X ++ Y) := by
  refine ⟨?_, fun c k hk => ?_⟩
  · unfold FreeGroup.IsReduced
    exact List.IsChain.append hX.1 hY.1 fun a ha b hb e => absurd e (hj a ha b hb)
  · rcases List.infix_append_iff_ne_nil.mp hk with h | h | ⟨l₁, l₂, h1, h2, e, s1, p2⟩
    · exact hX.2 c k h
    · exact hY.2 c k h
    · exfalso
      have hl1 : ∀ x ∈ l₁, x = c := fun x hx => eq_of_mem_rep (e ▸ List.mem_append_left _ hx)
      have hl2 : ∀ x ∈ l₂, x = c := fun x hx => eq_of_mem_rep (e ▸ List.mem_append_right _ hx)
      obtain ⟨a, ha⟩ : ∃ a, l₁.getLast? = some a := by
        cases h : l₁.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp h) h1
        | some a => exact ⟨a, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, l₂.head? = some b := by
        cases l₂ with
        | nil => exact absurd rfl h2
        | cons b _ => exact ⟨b, rfl⟩
      have hXa : X.getLast? = some a := by
        obtain ⟨t, rfl⟩ := s1
        rw [List.getLast?_append, ha]
        rfl
      have hYb : Y.head? = some b := by
        obtain ⟨t, rfl⟩ := p2
        rw [List.head?_append, hb]
        rfl
      have ea : a = c := hl1 a (List.mem_of_getLast? ha)
      have eb : b = c := hl2 b (List.mem_of_head? hb)
      exact hj a hXa b hYb (by rw [ea, eb])

theorem NF.glue {n : ℕ} {P M S : Wd m} (h1 : NF n (P ++ M)) (h2 : NF n (M ++ S))
    {a b : Fin m × Bool} (hab : [a, b] <:+: M) (hne : a.1 ≠ b.1) : NF n (P ++ M ++ S) := by
  have hM0 : M ≠ [] := by
    rintro rfl
    have := hab.length_le
    simp at this
  refine ⟨?_, fun c k hk => ?_⟩
  · unfold FreeGroup.IsReduced
    refine List.IsChain.append h1.1 ((h2.1.infix List.infix_append_right)) ?_
    intro x hx y hy
    have hx' : x ∈ M.getLast? := by
      rw [List.getLast?_append_of_ne_nil _ hM0] at hx
      exact hx
    have h2c : List.IsChain _ (M ++ S) := h2.1
    exact (List.isChain_append.mp h2c).2.2 x hx' y hy
  · rcases List.infix_append_iff.mp hk with h | h | ⟨l₁, l₂, e, s1, p2⟩
    · exact h1.2 c k h
    · exact h2.2 c k (h.trans List.infix_append_right)
    · rcases List.suffix_or_suffix_of_suffix s1 (List.suffix_append P M) with h | h
      · refine h2.2 c k ?_
        rw [e]
        obtain ⟨t, rfl⟩ := h
        obtain ⟨u, rfl⟩ := p2
        exact ⟨t, u, by simp⟩
      · exfalso
        have hMk : [a, b] <:+: List.replicate k c := by
          rw [e]
          exact hab.trans (h.isInfix.trans List.infix_append_left)
        have ea : a = c := eq_of_mem_rep (hMk.subset (by simp))
        have eb : b = c := eq_of_mem_rep (hMk.subset (by simp))
        exact hne (by rw [ea, eb])

open Classical in
noncomputable def push (n : ℕ) (c : Fin m × Bool) : Wd m → Wd m
  | [] => [c]
  | d :: L => if d = li c then L
      else if List.replicate (n / 2) c <+: d :: L then
        List.replicate (n / 2) (li c) ++ (d :: L).drop (n / 2)
      else c :: d :: L

noncomputable def can1 (n : ℕ) (X : Wd m) : Wd m := X.foldr (push n) []

theorem can1_cons (n : ℕ) (c : Fin m × Bool) (X : Wd m) :
    can1 n (c :: X) = push n c (can1 n X) := rfl

theorem nf_push {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1) (c : Fin m × Bool) {L : Wd m}
    (hL : NF n L) : NF n (push n c L) := by
  have h2 : 2 * (n / 2) + 1 = n := by omega
  have h1 : 1 ≤ n / 2 := by omega
  cases L with
  | nil => exact nf_of_chain hn (List.isChain_singleton c)
  | cons d L' =>
    simp only [push]
    split_ifs with hd hp
    · exact hL.infix (List.suffix_cons d L').isInfix
    · obtain ⟨R, hR⟩ := hp
      have hdrop : (d :: L').drop (n / 2) = R := by rw [← hR]; simp
      rw [hdrop]
      have hRnf : NF n R := hL.infix (by rw [← hR]; exact List.infix_append_right)
      refine NF.append (nf_rep _ (by omega)) hRnf ?_
      intro a ha b hb e
      have ea : a = li c := eq_of_mem_rep (List.mem_of_getLast? ha)
      rw [ea] at e
      obtain ⟨R', rfl⟩ : ∃ R', R = b :: R' := by
        cases R with
        | nil => simp at hb
        | cons b' R' => simp at hb; exact ⟨R', by rw [hb]⟩
      have hred : List.IsChain (fun a b : Fin m × Bool => a.1 = b.1 → a.2 = b.2)
          (List.replicate (n / 2) c ++ b :: R') := by
        have := hL.1
        rw [← hR] at this
        exact this
      have hcb := (List.isChain_append.mp hred).2.2 c (by
        rw [List.getLast?_replicate, ite_eq_right_iff.mpr (fun h => absurd h (by omega))]; rfl) b rfl
      have eb : b = c := Prod.ext e.symm (hcb e).symm
      have := hL.2 c (n / 2 + 1) ⟨[], R', by rw [← hR, eb]; simp [List.replicate_succ']⟩
      omega
    · refine ⟨?_, fun e k hk => ?_⟩
      · rw [FreeGroup.isReduced_cons_cons]
        refine ⟨fun e1 => ?_, hL.1⟩
        by_contra e2
        apply hd
        obtain ⟨c1, c2⟩ := c
        obtain ⟨d1, d2⟩ := d
        simp only at e1 e2
        subst e1
        cases c2 <;> cases d2 <;> simp_all [li]
      · rcases List.infix_cons_iff.mp hk with h | h
        · rcases List.prefix_cons_iff.mp h with h0 | ⟨t, ht, htp⟩
          · have := congrArg List.length h0
            simp at this
            omega
          · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
              cases k with
              | zero => simp at ht
              | succ k' => exact ⟨k', rfl⟩
            rw [List.replicate_succ] at ht
            obtain ⟨rfl, rfl⟩ := List.cons.inj ht
            by_contra hlt
            apply hp
            exact List.IsPrefix.trans
              ⟨List.replicate (k' - n / 2) e, by rw [← List.replicate_add]; congr 1; omega⟩ htp
        · exact hL.2 e k h

theorem nf_can1 {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1) (X : Wd m) : NF n (can1 n X) := by
  induction X with
  | nil => exact nf_nil (by omega)
  | cons c X ih => exact nf_push hn hodd c ih

section Eqv

variable {N : Subgroup (FreeGroup (Fin m))} [hNn : N.Normal]

theorem invRev_rep (b : ℕ) (c : Fin m × Bool) :
    FreeGroup.invRev (List.replicate b c) = List.replicate b (li c) := by
  simp [FreeGroup.invRev, List.map_replicate, List.reverse_replicate]

theorem mk_rep_li (b : ℕ) (c : Fin m × Bool) :
    FreeGroup.mk (List.replicate b (li c)) = (FreeGroup.mk (List.replicate b c))⁻¹ := by
  rw [FreeGroup.inv_mk, invRev_rep]

theorem flip_mem {n : ℕ} (hN : ∀ c : Fin m × Bool, FreeGroup.mk (List.replicate n c) ∈ N)
    (L R : Wd m) (c : Fin m × Bool) {a b : ℕ} (hab : a + b = n) :
    (FreeGroup.mk (L ++ List.replicate a c ++ R))⁻¹ *
      FreeGroup.mk (L ++ List.replicate b (li c) ++ R) ∈ N := by
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
    mk_rep_li]
  set x := FreeGroup.mk L
  set y := FreeGroup.mk R
  set p := FreeGroup.mk (List.replicate a c)
  set q := FreeGroup.mk (List.replicate b c)
  have hqp : q * p = FreeGroup.mk (List.replicate n c) := by
    rw [FreeGroup.mul_mk, ← List.replicate_add, show b + a = n by omega]
  have e : (x * p * y)⁻¹ * (x * q⁻¹ * y) = y⁻¹ * (q * p)⁻¹ * y⁻¹⁻¹ := by group
  rw [e, hqp]
  exact hNn.conj_mem _ (inv_mem (hN c)) _

theorem push_mem {n : ℕ} (hodd : n % 2 = 1)
    (hN : ∀ c : Fin m × Bool, FreeGroup.mk (List.replicate n c) ∈ N) (c : Fin m × Bool)
    (L : Wd m) : (FreeGroup.mk (c :: L))⁻¹ * FreeGroup.mk (push n c L) ∈ N := by
  cases L with
  | nil =>
    show (FreeGroup.mk [c])⁻¹ * FreeGroup.mk [c] ∈ N
    rw [inv_mul_cancel]
    exact one_mem N
  | cons d L' =>
    simp only [push]
    split_ifs with hd hp
    · have e : FreeGroup.mk (c :: d :: L') = FreeGroup.mk L' := by
        rw [hd, show c :: li c :: L' = [c] ++ [li c] ++ L' from rfl, ← FreeGroup.mul_mk,
          ← FreeGroup.mul_mk, show [li c] = List.replicate 1 (li c) from rfl, mk_rep_li,
          show List.replicate 1 c = [c] from rfl, mul_inv_cancel, one_mul]
      rw [e, inv_mul_cancel]
      exact one_mem N
    · obtain ⟨R, hR⟩ := hp
      have hdrop : (d :: L').drop (n / 2) = R := by rw [← hR]; simp
      rw [hdrop, ← hR]
      have e : c :: (List.replicate (n / 2) c ++ R) = [] ++ List.replicate (n / 2 + 1) c ++ R := by
        simp [List.replicate_succ]
      rw [e, show List.replicate (n / 2) (li c) ++ R = [] ++ List.replicate (n / 2) (li c) ++ R
        from rfl]
      exact flip_mem hN [] R c (by omega)
    · rw [inv_mul_cancel]
      exact one_mem N

theorem can1_mem {n : ℕ} (hodd : n % 2 = 1)
    (hN : ∀ c : Fin m × Bool, FreeGroup.mk (List.replicate n c) ∈ N) (X : Wd m) :
    (FreeGroup.mk X)⁻¹ * FreeGroup.mk (can1 n X) ∈ N := by
  induction X with
  | nil =>
    show (FreeGroup.mk [])⁻¹ * FreeGroup.mk [] ∈ N
    rw [inv_mul_cancel]
    exact one_mem N
  | cons c X ih =>
    rw [can1_cons]
    have h2 := push_mem hodd hN c (can1 n X)
    have e : (FreeGroup.mk (c :: X))⁻¹ * FreeGroup.mk (push n c (can1 n X)) =
        ((FreeGroup.mk X)⁻¹ * FreeGroup.mk (can1 n X)) *
          ((FreeGroup.mk (c :: can1 n X))⁻¹ * FreeGroup.mk (push n c (can1 n X))) := by
      rw [show c :: X = [c] ++ X from rfl, show c :: can1 n X = [c] ++ can1 n X from rfl,
        ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
      group
    rw [e]
    exact mul_mem ih h2

end Eqv

theorem frac_rep {d : Fin m × Bool} {x : Wd m} (hf : FracPower [d] x) :
    x = List.replicate x.length d := by
  obtain ⟨N, hN⟩ := hf
  rw [List.flatten_replicate_singleton] at hN
  exact List.eq_replicate_iff.mpr ⟨rfl, fun e he => eq_of_mem_rep (hN.subset he)⟩


theorem exists_run_prefix (c : Fin m × Bool) :
    ∀ L : Wd m, ∃ b L₀, L = List.replicate b c ++ L₀ ∧ L₀.head? ≠ some c
  | [] => ⟨0, [], rfl, by simp⟩
  | d :: L => by
    by_cases hd : d = c
    · obtain ⟨b, L₀, e, h⟩ := exists_run_prefix c L
      exact ⟨b + 1, L₀, by rw [e, hd, List.replicate_succ]; rfl, h⟩
    · exact ⟨0, d :: L, rfl, by simpa using hd⟩

theorem exists_run_suffix (c : Fin m × Bool) (L : Wd m) :
    ∃ L₀ a, L = L₀ ++ List.replicate a c ∧ L₀.getLast? ≠ some c := by
  obtain ⟨a, L₁, e, h⟩ := exists_run_prefix c L.reverse
  refine ⟨L₁.reverse, a, ?_, by rw [List.getLast?_reverse]; exact h⟩
  have := congrArg List.reverse e
  rw [List.reverse_reverse, List.reverse_append, List.reverse_replicate] at this
  exact this

theorem head_of_prefix_all {c : Fin m × Bool} {l Y : Wd m} (hne : l ≠ [])
    (hall : ∀ x ∈ l, x = c) (hp : l <+: Y) : Y.head? = some c := by
  obtain ⟨t, rfl⟩ := hp
  cases l with
  | nil => exact absurd rfl hne
  | cons y l => simp [hall y (by simp)]

theorem last_of_suffix_all {c : Fin m × Bool} {l X : Wd m} (hne : l ≠ [])
    (hall : ∀ x ∈ l, x = c) (hs : l <:+ X) : X.getLast? = some c := by
  obtain ⟨t, rfl⟩ := hs
  obtain ⟨z, hz⟩ : ∃ z, l.getLast? = some z := by
    cases h : l.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
    | some z => exact ⟨z, rfl⟩
  rw [List.getLast?_append, hz, hall z (List.mem_of_getLast? hz)]
  rfl

theorem run_split {c : Fin m × Bool} {k s : ℕ} {X Y : Wd m}
    (hX : X.getLast? ≠ some c) (hY : Y.head? ≠ some c)
    (h : List.replicate k c <:+: X ++ List.replicate s c ++ Y) :
    List.replicate k c <:+: X ∨ List.replicate k c <:+: Y ∨ k ≤ s := by
  rcases List.infix_append_iff_ne_nil.mp h with h1 | h1 | ⟨l₁, l₂, n1, n2, e1, s1, p2⟩
  · rcases List.infix_append_iff_ne_nil.mp h1 with h2 | h2 | ⟨l₃, l₄, n3, n4, e2, s3, p4⟩
    · exact Or.inl h2
    · have := h2.length_le
      simp at this
      exact Or.inr (Or.inr this)
    · exfalso
      exact hX (last_of_suffix_all n3
        (fun x hx => eq_of_mem_rep (e2 ▸ List.mem_append_left _ hx)) s3)
  · exact Or.inr (Or.inl h1)
  · exfalso
    exact hY (head_of_prefix_all n2
      (fun x hx => eq_of_mem_rep (e1 ▸ List.mem_append_right _ hx)) p2)

theorem adj_eq {L₁ L₂ : Wd m} {a b : Fin m × Bool}
    (h : FreeGroup.IsReduced (L₁ ++ a :: b :: L₂)) (e : a.1 = b.1) : a = b := by
  have h' : List.IsChain (fun a b : Fin m × Bool => a.1 = b.1 → a.2 = b.2) (a :: b :: L₂) :=
    List.IsChain.infix h List.infix_append_right
  rw [List.isChain_cons_cons] at h'
  exact Prod.ext e (h'.1 e)

theorem all_eq_of_no_break : ∀ {L : Wd m} {a : Fin m × Bool}, FreeGroup.IsReduced (a :: L) →
    (∀ x y, [x, y] <:+: a :: L → x.1 = y.1) → ∀ z ∈ a :: L, z = a
  | [], a, _, _, z, hz => by simpa using hz
  | b :: L, a, hr, hb, z, hz => by
    have eab : a = b := by
      have := hb a b ⟨[], L, rfl⟩
      exact adj_eq (L₁ := []) hr this
    have ih := all_eq_of_no_break (L := L) (a := b) (FreeGroup.IsReduced.infix hr
      (List.suffix_cons a (b :: L)).isInfix)
      (fun x y hxy => hb x y (hxy.trans (List.suffix_cons a (b :: L)).isInfix))
    rcases List.mem_cons.mp hz with rfl | hz
    · rfl
    · rw [ih z hz, eab]

theorem flatten_rep_succ (j : ℕ) (A : Wd m) :
    (List.replicate (j + 1) A).flatten = (List.replicate j A).flatten ++ A := by
  rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]

theorem pow_prefix (L R A : Wd m) {j t : ℕ} (h : j ≤ t) :
    L ++ (List.replicate j A).flatten <:+: L ++ (List.replicate t A).flatten ++ R := by
  obtain ⟨d, rfl⟩ : ∃ d, t = j + d := ⟨t - j, by omega⟩
  rw [List.replicate_add, List.flatten_append]
  exact ⟨[], (List.replicate d A).flatten ++ R, by simp only [List.nil_append, List.append_assoc]⟩

theorem pow_suffix (L R A : Wd m) {j t : ℕ} (h : j ≤ t) :
    (List.replicate j A).flatten ++ R <:+: L ++ (List.replicate t A).flatten ++ R := by
  obtain ⟨d, rfl⟩ : ∃ d, t = d + j := ⟨t - j, by omega⟩
  rw [List.replicate_add, List.flatten_append]
  exact ⟨L ++ (List.replicate d A).flatten, [], by simp only [List.append_nil, List.append_assoc]⟩

theorem flatten_rep_two (A : Wd m) : (List.replicate 2 A).flatten = A ++ A := by
  simp [List.replicate_succ]

theorem flatten_rep_one (A : Wd m) : (List.replicate 1 A).flatten = A := by
  simp


end Burnside253.First
end

-- Burnside253/Extend
section
-- Adapted from Burnside367.Stage, Dec 2026. GPL-3.0-only.




/-! One rank, including selection, the uniform overlap theorem and IH13.
There is no cross-rank condition on the choice of product triangles. -/
namespace Burnside253.Step
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72c
variable {m n k w d : ℕ}

structure Canonical (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) : Prop where
  selected : D.Rel = Selection.nextRel T k
  can_ext : ∀ A, D.can A = D.can (T.can k A)
  ih1 : D.Can = D.can '' T.Can k
  ih2 : D.Can ⊆ T.Can k
  ih4 : ∀ A, A ∈ T.Can k →
    (∀ a u : Wd m, (List.replicate n a).flatten ∈ D.Rel → FracPower a u → u <:+: A →
      2 * u.length + (10 * 10 + 4) * a.length ≤ n * a.length) → A ∈ D.Can
  ih6 : ∀ A, A ∈ D.Can → D.can A = A
  ih7 : ∀ A, D.can (FreeGroup.invRev A) = FreeGroup.invRev (D.can A)
  ih8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
    D.can A = D.can B
  ih9 : ∀ A u, A ∈ D.Can → u <:+: A → u ≠ [] →
    FreeGroup.mk u ∉ relN (setData T D).Rel (k + 1)

structure Through12 (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) : Prop
    extends Canonical T D where
  ih10 : ∀ A B, A ∈ D.Can → B ∈ D.Can →
    (D.dec A B).Holds n 10 0 (setData T D).Rel D.can (k + 1) A B
  ih11 : ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
    (∀ j, j ≤ k + 1 → (List.replicate n A).flatten ∉ (setData T D).Rel j) →
    L₁ ++ (List.replicate 10 A).flatten ++ R₁ ∈ D.Can →
    L₂ ++ (List.replicate 10 A).flatten ++ R₂ ∈ D.Can →
    ∀ N, 10 ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ D.Can
  ih12 : ∀ (A A₁ : Wd m), A ∈ D.Can → A₁ <+: A →
    ∃ A₁' D₁ D₃ : Wd m, CanTriAt n 10 (setData T D).Rel (k + 1) (k + 1) D₁ [] D₃ ∧
      A₁ = A₁' ++ D₁ ∧ D.can A₁ = A₁' ++ D₃

structure Partial (m n : ℕ) (R : ℕ∞) extends Tower m n 10 0 R where
  h7 : toTower.H7
  h11 : toTower.H11
  h12 : toTower.H12 0

theorem new_rel (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (C : Through12 T D) :
    (setData T D).Rel (k+1) = Selection.nextRel T k :=
  (setData_rel_succ T D).trans C.selected

theorem new_ih3 (hn : 1 ≤ n) (T : TowerFull m n 10 0 (k : ℕ∞))
    (D : RankData m) (C : Through12 T D) : (setData T D).toTower.IH3At (k+1) :=
  Selection.next_ih3 _ hn le_rfl (fun _ hj => setData_rel_of_le T D hj) (new_rel T D C)

def partialTower (hn : 1 ≤ n) (T : TowerFull m n 10 0 (k : ℕ∞))
    (D : RankData m) (C : Through12 T D) :
    Partial m n ((k + 1 : ℕ) : ℕ∞) where
  Rel := (setData T D).Rel
  Can := (setData T D).Can
  can := (setData T D).can
  can_zero := (setData T D).can_zero
  can_succ := fun i hi A => by
    rcases cast_le_succ_cases hi with h | h
    · exact (setData T D).can_succ i h A
    · obtain rfl : i = k := by omega
      rw [setData_can_succ, setData_can_of_le T D le_rfl]
      exact C.can_ext A
  ih1_zero := (setData T D).ih1_zero
  ih1 := fun i hi => by
    rcases cast_le_succ_cases hi with h | h
    · exact (setData T D).ih1 i h
    · obtain rfl : i = k := by omega
      rw [setData_Can_succ, setData_can_succ, setData_Can_of_le T D le_rfl]
      exact C.ih1
  ih2 := fun i hi => by
    rcases cast_le_succ_cases hi with h | h
    · exact (setData T D).ih2 i h
    · obtain rfl : i = k := by omega
      rw [setData_Can_succ, setData_Can_of_le T D le_rfl]
      exact C.ih2
  ih3_zero := (setData T D).ih3_zero
  ih3_pow := fun i hi hi1 => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih3_pow i h hi1
    · exact (new_ih3 hn T D C).1
  ih3_shift := fun i hi => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih3_shift i h
    · exact (new_ih3 hn T D C).2.1
  ih3_inv := fun i hi => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih3_inv i h
    · exact (new_ih3 hn T D C).2.2.1
  ih3_disj := fun i j hi hj hne => by
    rcases cast_le_succ_cases hi with h | rfl <;> rcases cast_le_succ_cases hj with h' | rfl
    · exact (setData T D).ih3_disj i j h h' hne
    · exact (new_ih3 hn T D C).2.2.2 i (by have := cast_le_cast h; omega)
    · exact ((new_ih3 hn T D C).2.2.2 j
        (by have := cast_le_cast h'; omega)).symm
    · exact absurd rfl hne
  ih4 := fun i hi A hA hfrac => by
    rcases cast_le_succ_cases hi with h | h
    · exact (setData T D).ih4 i h A hA hfrac
    · obtain rfl : i = k := by omega
      rw [setData_Can_succ]
      rw [setData_Can_of_le T D le_rfl] at hA
      refine C.ih4 A hA (fun a u hrel hf hu => hfrac a u ?_ hf hu)
      rw [setData_rel_succ]
      exact hrel
  ih6 := fun i hi A hA => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih6 i h A hA
    · rw [setData_can_succ]
      rw [setData_Can_succ] at hA
      exact C.ih6 A hA
  ih8 := fun i hi A B => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih8 i h A B
    · rw [setData_can_succ]
      exact C.ih8 A B
  dec := (setData T D).dec
  ih10 := fun i hi A B hA hB => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih10 i h A B hA hB
    · rw [setData_can_succ, setData_dec_succ]
      rw [setData_Can_succ] at hA hB
      exact C.ih10 A B hA hB
  h7 := fun i hi A => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih7 i h A
    · rw [setData_can_succ]
      exact C.ih7 A
  h11 := fun i hi A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih11 i h A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN
    · rw [setData_Can_succ] at h1 h2 ⊢
      exact C.ih11 A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN
  h12 := fun i hi A A₁ hA hpre => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih12 i h A A₁ hA hpre
    · rw [setData_Can_succ] at hA
      obtain ⟨A₁', D₁, D₃, ht, he, hc⟩ := C.ih12 A A₁ hA hpre
      refine ⟨A₁', D₁, D₃, ht, he, ?_⟩
      rw [setData_can_succ]
      exact hc

/-- The old rank suffices. The can/Can/dec entries of D are arbitrary. -/
theorem descent_before_choice (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (hD : D.Rel = Selection.nextRel T k)
    (hn : 110 ≤ n) (sum : w + d = n) (hd : 31 ≤ d) (gap : 82 + d < w) :
    ShortPeriod (setData T D).toTower k w := by
  have rel := (setData_rel_succ T D).trans hD
  have h3 := Selection.next_ih3 (setData T D).toTower (by omega) le_rfl
    (fun _ hj => setData_rel_of_le T D hj) rel
  exact short_period _ hn sum hd gap (setData T D).ih7 (setData T D).ih12 le_rfl h3
    ((setData T D).ih9 k le_rfl) (RootOverlap.ofSelection _ (by omega) rel)
    ((setData T D).ih13 k le_rfl)

/-- Only the relator list at the next rank is filled in. -/
def withRoots (T : TowerFull m n 10 0 (k : ℕ∞)) : RankData m where
  Rel := Selection.nextRel T k
  Can := T.Can k
  can := T.can k
  dec := T.dec k

theorem descent_selected (T : TowerFull m n 10 0 (k : ℕ∞))
    (hn : 110 ≤ n) (sum : w + d = n) (hd : 31 ≤ d) (gap : 82 + d < w) :
    ShortPeriod (setData T (withRoots T)).toTower k w :=
  descent_before_choice T _ rfl hn sum hd gap

structure Parameters (n w d : ℕ) : Prop where
  lower : 188 ≤ n
  sum : w+d = n
  size : 31 ≤ d
  margin : 82+d < w

structure Input (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (w : ℕ) : Prop
    extends Through12 T D where
  rows : TwoRows (setData T D).toTower k (w+10)

variable (p : Parameters n w d) (T : TowerFull m n 10 0 (k : ℕ∞))
  (s : Selection.UpTo T k) (D : RankData m) (H : Input T D w)

def finish : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞) :=
  let hn : 1 ≤ n := le_trans (by decide) p.lower
  let U := partialTower hn T D H.toThrough12
  { toTower := U.toTower
    ih5 := fun i j hj x y c hi hij hx hy hcx hcy => by
      rcases cast_le_succ_cases hj with h | rfl
      · exact (setData T D).ih5 i j h x y c hi hij hx hy hcx hcy
      · exact Selection.next_ih5 U.toTower hn le_rfl s (fun _ h => setData_rel_of_le T D h)
          (new_rel T D H.toThrough12) i x y c hi hij hx hy hcx hcy
    ih7 := U.h7
    ih9 := fun i hi A u hA hu hne => by
      rcases cast_le_succ_cases hi with h | rfl
      · exact (setData T D).ih9 i h A u hA hu hne
      · change A ∈ (setData T D).Can (k+1) at hA
        rw [setData_Can_succ] at hA
        exact H.ih9 A u hA hu hne
    ih11 := U.h11
    ih12 := U.h12
    ih13 := fun i hi => by
      rcases cast_le_succ_cases hi with h | rfl
      · exact (setData T D).ih13 i h
      · have desc := descent_before_choice T D H.selected (le_trans (by decide) p.lower)
          p.sum p.size p.margin
        exact ih13_of_rows U.toTower U.h7 U.h11 U.h12 le_rfl
          (show 32 ≤ w by have := p.margin; omega) desc H.rows }

theorem finish_extends : (finish p T s D H).ExtendsBelow T (k+1) :=
  setData_extends T D

theorem finish_spec (hk : 1 ≤ k) : Selection.UpTo (finish p T s D H) (k+1) :=
  s.step hk (fun _ h => setData_Can_of_le T D h) (fun _ h => setData_rel_of_le T D h)
    (new_rel T D H.toThrough12)

end Burnside253.Step
end

-- Burnside253/LocalGeometry
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Exact bounds for old canonicalisation inside the next-rank step.
The three cutoffs preserve fractional periods, with no floor-of-a-measure loss. -/
namespace Burnside253.LocalGeometry
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72

variable {m n k : ℕ} {R : ℕ∞} {a U V A : Wd m} {B : ℕ}

open Classical in
private noncomputable def test (a : Wd m) (B : ℕ) (U : Wd m) : ℕ :=
  if Sec72.Bnd a B U then 0 else
  if Sec72.Bnd a (B+10*a.length) U then 10 else
  if Sec72.Bnd a (B+20*a.length) U then 20 else 30

private theorem test_mono (a : Wd m) (B : ℕ) (h : U <:+: V) : test a B U ≤ test a B V := by
  classical
  have down : ∀ b, Sec72.Bnd a b V → Sec72.Bnd a b U :=
    fun _ hb => hb.mono_infix h
  unfold test
  split_ifs <;> first | omega | solve_by_elim

private theorem test_step (a : Wd m) (B : ℕ)
    (f : ∀ b, Sec72.Bnd a b U → Sec72.Bnd a (b+10*a.length) V) :
    test a B V ≤ test a B U + 10 := by
  classical
  have h₀ := f B
  have h₁ := f (B+10*a.length)
  rw [show B+10*a.length+10*a.length = B+20*a.length by omega] at h₁
  unfold test
  split_ifs <;> first | omega | solve_by_elim

/-- For any phase and period from the selected list, canonicalising a
subword increases the cutoff in letters by at most 20p when B ≥ 20p. -/
theorem subword_letters (T : TowerFull m n 10 0 R) (hi : (k : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (k+1)) (ha : a ∈ Rt T.toTower (k+1))
    (hA : A ∈ T.Can k) (hin : U <:+: A) (hb : 20*a.length ≤ B) (hu : Sec72.Bnd a B U) :
    Sec72.Bnd a (B+20*a.length) (T.can k U) := by
  classical
  have short {t : ℕ} {F : Wd m} (h : Sec72.Free (Rt T.toTower (k+1)) t F) :
      Sec72.Bnd a (t*a.length) F := Sec72.Free.bnd (rt_rot T.toTower h3) ha h
  have aux := subword_bound T.toTower T.ih7 T.ih12 hi h3 (test a B)
    (test_mono a B)
    (fun {E F} he hf => by
      have h := ((short he).append (short hf)).mono
        (show 20*a.length+20*a.length ≤ B+20*a.length by omega)
      unfold test
      split_ifs <;> omega)
    (fun {X Y} h => test_step a B (fun b hy => by
      rw [Nat.add_comm b]
      exact (short h).append hy))
    (fun {X Y} h => test_step a B (fun _ hx => hx.append (short h)))
    (fun h => by
      have h' := (short h).mono hb
      unfold test
      rw [ite_eq_left h']) hA hin
  unfold test at aux
  rw [ite_eq_left hu] at aux
  change (if Sec72.Bnd a B (T.can k U) then 0 else
    if Sec72.Bnd a (B+10*a.length) (T.can k U) then 10 else
    if Sec72.Bnd a (B+20*a.length) (T.can k U) then 20 else 30) ≤ 0+20 at aux
  split_ifs at aux with h₀ h₁ h₂
  · exact h₀.mono (by omega)
  · exact h₁.mono (by omega)
  · exact h₂
  · omega

/-- q is twice the maximum allowed number of periods. -/
def Fits (S : Set (Wd m)) (q : ℕ) (U : Wd m) : Prop :=
  ∀ a ∈ S, ∀ u : Wd m, u <:+: U → FracPower a u → 2*u.length ≤ q*a.length

variable {S : Set (Wd m)} {q : ℕ}

theorem Fits.infix (h : Fits S q V) (hin : U <:+: V) : Fits S q U :=
  fun a ha u hu hf => h a ha u (hu.trans hin) hf

theorem Fits.mono {r : ℕ} (h : Fits S q V) (le : q ≤ r) : Fits S r V :=
  fun a ha u hu hf => (h a ha u hu hf).trans (Nat.mul_le_mul_right _ le)

theorem Fits.append {r : ℕ} (h : Fits S q U) (g : Fits S r V) : Fits S (q+r) (U++V) := by
  intro a ha u hu hf
  obtain ⟨u₁,u₂,e,h₁,h₂⟩ := infix_append_split hu
  rw [e] at hf ⊢
  have hleft := h a ha u₁ h₁ (Sec72.fracPower_infix hf List.infix_append_left)
  have hright := g a ha u₂ h₂ (Sec72.fracPower_infix hf List.infix_append_right)
  rw [List.length_append, Nat.add_mul]
  omega

theorem subword_fit (T : TowerFull m n 10 0 R) (hi : (k : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (k+1)) (hA : A ∈ T.Can k) (hin : U <:+: A)
    (hq : 40 ≤ q) (hu : Fits (Rt T.toTower (k+1)) q U) :
    Fits (Rt T.toTower (k+1)) (q+40) (T.can k U) := by
  intro a ha v hv hf
  have hmul := Nat.mul_le_mul_right a.length hq
  have hub : Sec72.Bnd a (q*a.length/2+1) U := by
    intro u hs hfrac
    have := hu _ ha _ hs hfrac
    omega
  have := subword_letters T hi h3 ha hA hin (by omega) hub v hv hf
  rw [Nat.add_mul]
  omega

variable (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)

def roots (D : RankData m) (n : ℕ) : Set (Wd m) :=
  {a | (List.replicate n a).flatten ∈ D.Rel}

theorem rt_eq : Rt (setData T D).toTower (k+1) = roots D n := by
  unfold Rt roots
  rw [setData_rel_succ]

theorem selected_ih3 (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k) :
    (setData T D).toTower.IH3At (k+1) :=
  Selection.next_ih3 _ hn le_rfl (fun _ h => setData_rel_of_le T D h)
    ((setData_rel_succ T D).trans sel)

theorem subword_selected (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hA : A ∈ T.Can k) (hin : U <:+: A) (hq : 40 ≤ q)
    (hu : Fits (roots D n) q U) : Fits (roots D n) (q+40) (T.can k U) := by
  rw [← rt_eq T D] at hu ⊢
  rw [← setData_Can_of_le T D le_rfl] at hA
  rw [← setData_can_of_le T D le_rfl]
  exact subword_fit _ le_rfl (selected_ih3 T D hn sel) hA hin hq hu

/-- The old quotient always maps to the new one. -/
theorem old_subgroup : T.toTower.N k ≤ relN (setData T D).Rel (k+1) := by
  unfold Tower.N relN
  apply Subgroup.normalClosure_mono
  rintro _ ⟨w,⟨j,hj,hw⟩,rfl⟩
  exact ⟨w,⟨j,by omega,by rw [setData_rel_of_le T D hj]; exact hw⟩,rfl⟩

/-- Local output requirements. The kernel test is needed in both
directions. Nonvanishing, in contrast, is only needed on short inputs. -/
structure Choice (cap : ℕ := 62) : Prop where
  selected : D.Rel = Selection.nextRel T k
  range : ∀ W, D.can W ∈ D.Can
  output : ∀ A ∈ D.Can, A ∈ T.Can k ∧ Fits (roots D n) (n+cap) A
  fixes : ∀ A ∈ D.Can, D.can A = A
  small : ∀ A ∈ T.Can k, Fits (roots D n) (n-104) A → D.can A = A
  mirror : ∀ A, D.can (FreeGroup.invRev A) = FreeGroup.invRev (D.can A)
  kernel : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k+1) ↔
    D.can A = D.can B
  nonempty : ∀ A ∈ T.Can k, Fits (roots D n) (n+cap+40) A →
    (∃ X ∈ D.Can, ∃ U, U <:+: X ∧ A = T.can k U) → A ≠ [] → D.can A ≠ []

variable {cap : ℕ}

theorem Choice.ext (h : Choice T D cap) (W : Wd m) :
    D.can W = D.can (T.can k W) :=
  (h.kernel W _).mp (old_subgroup T D (T.toTower.can_equiv le_rfl W))

theorem ih9 (hn : 110 ≤ n) (h : Choice T D cap) (hA : A ∈ D.Can)
    (hin : U <:+: A) (hne : U ≠ []) : FreeGroup.mk U ∉ relN (setData T D).Rel (k+1) := by
  obtain ⟨hA',fit⟩ := h.output _ hA
  have hu := subword_selected T D (by omega) h.selected hA' hin
    (by omega : 40 ≤ n+cap) (fit.infix hin)
  have h0 : ([] : Wd m) ∈ T.Can k := by
    have := T.toTower.can_mem k le_rfl []
    rwa [T.toTower.can_nil (by omega) le_rfl] at this
  have h0' := h.small [] h0 (by
    intro a ha u hx hf
    have := hx.length_le
    rw [List.length_nil] at this
    omega)
  have hne' : T.can k U ≠ [] := by
    intro e
    apply T.ih9 k le_rfl A U hA' hin hne
    have hm := (T.ih8 k le_rfl [] U).mpr
      ((T.toTower.can_nil (by omega) le_rfl).trans e.symm)
    simpa only [show FreeGroup.mk ([] : Wd m) = 1 from rfl,inv_one,one_mul] using hm
  intro hbad
  apply h.nonempty _ (T.toTower.can_mem k le_rfl U) hu ⟨A,hA,U,hin,rfl⟩ hne'
  rw [← Choice.ext T D h, ← h0']
  exact ((h.kernel [] U).mp (by
    rw [show FreeGroup.mk ([] : Wd m) = 1 from rfl,inv_one,one_mul]
    exact hbad)).symm

theorem canonical (hn : 110 ≤ n) (h : Choice T D cap) : Step.Canonical T D := by
  refine ⟨h.selected, Choice.ext T D h,?_,fun _ hA => (h.output _ hA).1,
    ?_,h.fixes,h.mirror,h.kernel,fun _ _ => ih9 T D hn h⟩
  · ext A
    constructor
    · intro ha
      exact ⟨A,(h.output _ ha).1,h.fixes _ ha⟩
    · rintro ⟨B,_,rfl⟩
      exact h.range _
  · intro A hA hb
    have fix : D.can A = A := by
      apply h.small _ hA
      intro a ha u hu hf
      have hlen := hb a u ha hf hu
      rw [Nat.sub_mul]
      omega
    exact fix ▸ h.range A

/-- The one-letter tail estimate. The free side costs at most 10p−1
letters, and the one extra letter is consequently absorbed exactly. -/
theorem tails (hn : 110 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hA : A ∈ T.Can k) (x : Fin m × Bool) :
    ∃ P U V, A = P ++ U ∧ T.can k (A ++ [x]) = P ++ V ∧
      Fits (roots D n) 20 U ∧ Fits (roots D n) 20 V := by
  have h3 := selected_ih3 T D (by omega) sel
  have hx : [x] ∈ T.Can k := T.toTower.mem_can_of_cubeFree (by omega)
    FreeGroup.IsReduced.singleton (Tower.cubeFree_of_length_lt (by simp)) k le_rfl
  have hA' : A ∈ (setData T D).Can k := by rw [setData_Can_of_le T D le_rfl]; exact hA
  have hx' : [x] ∈ (setData T D).Can k := by rw [setData_Can_of_le T D le_rfl]; exact hx
  obtain ⟨P,F,G,H,Q,Z,tri,eA,ex,_,ec⟩ :=
    (setData T D).toTower.ih10_exists le_rfl hA' hx'
  have e := congrArg List.length ex
  simp only [List.length_append,List.length_singleton,FreeGroup.invRev_length] at e
  obtain ⟨fF,_,fH⟩ := (setData T D).toTower.sideFree_zero k h3 _ _ _ tri
  rw [setData_can_of_le T D le_rfl] at ec
  have aux : ∀ Y J, (setData T D).toTower.Free k Y → J.length ≤ 1 →
      Fits (roots D n) 20 (Y ++ J) := by
    intro Y J free len
    rw [← rt_eq T D]
    intro a ha v hv hf
    obtain ⟨v₁,v₂,he,h₁,h₂⟩ := infix_append_split hv
    rw [he] at hf ⊢
    have h₁' := Sec72.Free.bnd (rt_rot _ h3) ha ((tfree_iff _ _ _).mp free)
      v₁ h₁ (Sec72.fracPower_infix hf List.infix_append_left)
    have h₂' := h₂.length_le
    rw [List.length_append]
    omega
  exact ⟨P,F++Z,H++Q,by rw [eA,List.append_assoc],by rw [ec,List.append_assoc],
    aux _ _ fF (by omega),aux _ _ fH (by omega)⟩

theorem post_fit (hn : 110 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hA : A ∈ T.Can k) (x : Fin m × Bool) (fit : Fits (roots D n) q A) :
    Fits (roots D n) (q+20) (T.can k (A ++ [x])) := by
  obtain ⟨P,U,V,he,hout,_,hv⟩ := tails T D hn sel hA x
  rw [hout]
  rw [he] at fit
  exact (fit.infix List.infix_append_left).append hv

/-- The long prefix survives with the same left context, in the old
canonical word after appending a letter. No maximality is required.
Inserting the inverse power at this anchor gives precisely the old
canonical result for the other endpoint followed by the same letter. -/
theorem transport (hn : 110 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (x : Fin m × Bool) {L u R : Wd m} (ha : a ∈ roots D n)
    (hA : L ++ u ++ R ∈ T.Can k) (hf : FracPower a u)
    (hl : 10*a.length < u.length) :
    ∃ v S, v <+: u ∧ u.length ≤ v.length+10*a.length ∧
      T.can k (L ++ u ++ R ++ [x]) = L ++ v ++ S ∧
      T.can k (L ++ FreeGroup.invRev (List.replicate n a).flatten ++ v ++ S) =
      T.can k (T.can k (L ++ FreeGroup.invRev (List.replicate n a).flatten ++ u ++ R) ++ [x]) := by
  obtain ⟨P,U,V,he,hout,hu,_⟩ := tails T D hn sel hA x
  have keep : ∃ v Q, v <+: u ∧ u.length ≤ v.length+10*a.length ∧ P = L ++ v ++ Q := by
    rcases List.append_eq_append_iff.mp he with ⟨Q,hP,_⟩ | ⟨F,hF,hU⟩
    · exact ⟨u,Q,List.prefix_refl _,by omega,hP⟩
    · rcases List.append_eq_append_iff.mp hF with ⟨v,hP,hu'⟩ | ⟨G,_,hg⟩
      · have hf' : FracPower a F :=
          Sec72.fracPower_infix hf ⟨v,[],by rw [hu',List.append_nil]⟩
        have := hu a ha F ⟨[],R,by rw [hU,List.nil_append]⟩ hf'
        exact ⟨v,[],⟨F,hu'.symm⟩,by rw [hu',List.length_append]; omega,by rw [hP,List.append_nil]⟩
      · have sub : u <:+: U := ⟨G,R,by rw [hU,hg]⟩
        have := hu a ha u sub hf
        omega
  obtain ⟨v,Q,hpre,hv,hP⟩ := keep
  have out : T.can k (L ++ u ++ R ++ [x]) = L ++ v ++ (Q ++ V) := by
    rw [hout,hP,List.append_assoc (L++v)]
  refine ⟨v,Q++V,hpre,hv,out,?_⟩
  have htail : T.toTower.cls k (v ++ (Q ++ V)) = T.toTower.cls k (u ++ (R ++ [x])) := by
    apply mul_left_cancel (a := T.toTower.cls k L)
    rw [← T.toTower.cls_append,← T.toTower.cls_append,← List.append_assoc L v,← out,
      T.toTower.cls_can le_rfl]
    simp only [List.append_assoc]
  rw [T.toTower.can_append_left le_rfl]
  apply (T.toTower.cls_eq_iff le_rfl).mp
  simp only [List.append_assoc]
  rw [T.toTower.cls_append,T.toTower.cls_append _ (FreeGroup.invRev _),htail,
    ← T.toTower.cls_append,← T.toTower.cls_append]

end Burnside253.LocalGeometry
end

-- Burnside253/Action
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Pass from a local map on old words to a global canonical map. The ambient
tower is only used for its relator list, never for new-rank canonicity. -/
namespace Burnside253.Action
open BurnsideOdd First
variable {m n k : ℕ} {R : ℕ∞} {Q : Type}
local notation "Letter" => Fin m × Bool

def Readable (ok : Wd m → Prop) (W : Wd m) : Prop := ∀ A, A <+: W → ok A

structure Chart (m : ℕ) (Q : Type) where
  F : Wd m → Q
  L : (Fin m × Bool) → Q → Q
  R : (Fin m × Bool) → Q → Q
  ok : Wd m → Prop
  left : ∀ A, ok (FreeGroup.invRev A) → ∀ x, L x (F A) = F (x::A)
  right : ∀ A, ok A → ∀ x, R x (F A) = F (A++[x])
  free : ∀ A B, FreeGroup.mk A = FreeGroup.mk B → F A = F B
  cover : ∀ q, ∃ A, F A = q ∧ Readable ok A ∧
    ∀ x, ok (x :: A) ∧ ok (FreeGroup.invRev A) ∧
      ok (FreeGroup.invRev (x :: A)) ∧ ok (FreeGroup.invRev (A ++ [x]))

namespace Chart
variable (C : Chart m Q)

theorem undo (x : Letter) (q : Q) : C.L (li x) (C.L x q) = q := by
  obtain ⟨A,rfl,h,adj⟩ := C.cover q
  rw [C.left A (adj x).2.1, C.left (x::A) (adj x).2.2.1]
  apply C.free
  change FreeGroup.mk (FreeGroup.invRev [x] ++ ([x] ++ A)) = _
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, inv_mul_cancel_left]

theorem commute (x y : Letter) (q : Q) : C.L x (C.R y q) = C.R y (C.L x q) := by
  obtain ⟨A,rfl,h,adj⟩ := C.cover q
  have ok := h A (List.prefix_refl A)
  rw [C.right _ ok, C.left A (adj x).2.1, C.left (A++[y]) (adj y).2.2.2, C.right _ (adj x).1]
  rfl

def perm (x : Letter) : Equiv.Perm Q where
  toFun := C.L x
  invFun := C.L (li x)
  left_inv := C.undo x
  right_inv q := by simpa only [li_li] using C.undo (li x) q

noncomputable def act : FreeGroup (Fin m) →* Equiv.Perm Q :=
  FreeGroup.lift (fun i => C.perm (i,true))

theorem letter (x : Letter) (q : Q) :
    C.act (FreeGroup.mk [x]) q = C.L x q := by
  rw [act,FreeGroup.lift_mk,List.map_singleton,List.prod_singleton]
  obtain ⟨_,b⟩ := x
  cases b <;> rfl

theorem act_cons (x : Letter) (A : Wd m) (q : Q) :
    C.act (FreeGroup.mk (x::A)) q = C.L x (C.act (FreeGroup.mk A) q) := by
  rw [show x :: A = [x] ++ A from rfl, ← FreeGroup.mul_mk,map_mul,
    Equiv.Perm.mul_apply, C.letter]

theorem comm_word (A : Wd m) (y : Letter) (q : Q) :
    C.act (FreeGroup.mk A) (C.R y q) = C.R y (C.act (FreeGroup.mk A) q) := by
  induction A with
  | nil => rw [show FreeGroup.mk ([] : Wd m) = 1 from rfl, map_one]; rfl
  | cons x A ih => rw [C.act_cons, C.act_cons, ih, C.commute]

noncomputable def eval (A : Wd m) := C.act (FreeGroup.mk A) (C.F [])

theorem eval_nil : C.eval [] = C.F [] := by
  unfold eval
  rw [show FreeGroup.mk ([] : Wd m) = 1 from rfl,map_one]; rfl

theorem act_snoc (A : Wd m) (x : Letter) :
    C.eval (A ++ [x]) = C.R x (C.eval A) := by
  have e := C.right [] (by
    obtain ⟨V,_,h,_⟩ := C.cover (C.F [])
    exact h [] List.nil_prefix) x
  have l := C.left [] (by
    obtain ⟨V,_,h,_⟩ := C.cover (C.F [])
    exact h [] List.nil_prefix) x
  unfold eval
  rw [← FreeGroup.mul_mk,map_mul,Equiv.Perm.mul_apply,C.letter,l]
  exact (congrArg (C.act (FreeGroup.mk A)) e.symm).trans (C.comm_word A x _)

theorem read (A : Wd m) (h : Readable C.ok A) : C.eval A = C.F A := by
  induction A using List.reverseRecOn with
  | nil => exact C.eval_nil
  | append_singleton A x ih =>
    have pre := List.prefix_append A [x]
    rw [C.act_snoc, ih (fun _ hp => h _ (hp.trans pre)), C.right _ (h A pre)]

theorem test (W : Wd m) (he : C.eval W = C.F []) :
    C.act (FreeGroup.mk W) = 1 := by
  ext q
  obtain ⟨A,rfl,h,-⟩ := C.cover q
  change C.act (FreeGroup.mk W) (C.F A) = C.F A
  rw [← C.read A h]
  clear h
  induction A using List.reverseRecOn with
  | nil => rw [C.eval_nil]; exact he
  | append_singleton A x ih => rw [C.act_snoc, C.comm_word, ih]

def Split (W : Wd m) : Prop :=
  ∃ P S : Wd m, W = P ++ S ∧ Readable C.ok P ∧ Readable C.ok (FreeGroup.invRev S) ∧
     C.F P = C.F (FreeGroup.invRev S)

theorem kill {W : Wd m} (hw : C.Split W) : C.act (FreeGroup.mk W) = 1 := by
  obtain ⟨P,S,rfl,hP,hS,e⟩ := hw
  have eq : C.eval P = C.eval (FreeGroup.invRev S) :=
    (C.read P hP).trans (e.trans (C.read _ hS).symm)
  have r : C.eval (S ++ P) = C.F [] := by
    unfold eval at *
    rw [← FreeGroup.mul_mk,map_mul,Equiv.Perm.mul_apply,eq,← FreeGroup.inv_mk,map_inv]
    exact Equiv.apply_symm_apply (C.act (FreeGroup.mk S)) _
  have h := C.test _ r
  rw [← FreeGroup.mul_mk,map_mul] at h ⊢
  exact mul_eq_one_comm.mp h

variable (U : Tower m n 10 0 R)

def Checks (k : ℕ) : Prop := ∀ j, j ≤ k → ∀ W ∈ U.Rel j, C.Split W

theorem factors (h : C.Checks U k) : U.N k ≤ C.act.ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨W,⟨j,hj,hw⟩,rfl⟩
  exact C.kill (h j hj W hw)

theorem agree (h : C.Checks U k) {A B : Wd m} (e : U.cls k A = U.cls k B) :
    C.eval A = C.eval B := by
  have he : (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ U.N k := QuotientGroup.eq.mp e
  have he' := MonoidHom.mem_ker.mp (C.factors U h he)
  rw [map_mul,map_inv,inv_mul_eq_one] at he'
  unfold eval
  rw [he']

variable (val : Q → Wd m)
def Sound (k : ℕ) : Prop := ∀ A, C.ok A → U.cls k (val (C.F A)) = U.cls k A

theorem correct (h : C.Sound U val k) (A : Wd m) :
    U.cls k (val (C.eval A)) = U.cls k A := by
  induction A with
  | nil =>
    rw [C.eval_nil]
    obtain ⟨V,_,r,_⟩ := C.cover (C.F [])
    exact h [] (r [] List.nil_prefix)
  | cons x A ih =>
    obtain ⟨B,hB,r,a⟩ := C.cover (C.eval A)
    have h0 := r B (List.prefix_refl _)
    have e : U.cls k B = U.cls k A := (h _ h0).symm.trans (by rw [hB]; exact ih)
    have e' : C.eval (x::A) = C.F (x::B) := by
      rw [show C.eval (x::A) = C.L x (C.eval A) from C.act_cons x A _, ← hB, C.left B (a x).2.1]
    rw [e',h _ (a x).1,show x :: B = [x]++B from rfl,show x :: A = [x]++A from rfl,
      U.cls_append, U.cls_append k [x] A, e]

theorem kernel (h : C.Checks U k) (hs : C.Sound U val k) (A B : Wd m) :
    (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ U.N k ↔ val (C.eval A) = val (C.eval B) := by
  constructor
  · exact fun e => congrArg val (C.agree U h (QuotientGroup.eq.mpr e))
  · intro e
    have eq : U.cls k A = U.cls k B := by
      rw [← C.correct U val hs A, ← C.correct U val hs B, e]
    exact QuotientGroup.eq.mp eq

theorem fixes (h : C.Checks U k) (hs : C.Sound U val k) (q : Q) :
    C.eval (val q) = q := by
  obtain ⟨A,rfl,hA,-⟩ := C.cover q
  exact (C.agree U h (hs _ (hA _ (List.prefix_refl _)))).trans (C.read _ hA)

def Reflects : Prop := ∀ q, ∃ A, C.F A = q ∧ Readable C.ok A ∧
  Readable C.ok (FreeGroup.invRev A) ∧
  val (C.F (FreeGroup.invRev A)) = FreeGroup.invRev (val q)

theorem mirror (h : C.Checks U k) (hs : C.Sound U val k) (inv : C.Reflects val)
    (W : Wd m) : val (C.eval (FreeGroup.invRev W)) = FreeGroup.invRev (val (C.eval W)) := by
  obtain ⟨B,hB,r,ri,e⟩ := inv (C.eval W)
  have eq : U.cls k B = U.cls k W := by
    rw [← hs B (r _ (List.prefix_refl _)), hB, C.correct U val hs]
  have eq' : U.cls k (FreeGroup.invRev W) = U.cls k (FreeGroup.invRev B) := by
    rw [U.cls_invRev,U.cls_invRev,eq]
  rw [C.agree U h eq', C.read _ ri,e]

end Chart
end Burnside253.Action
end

-- Burnside253/Certificate
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Action
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)

/-- All assertions about F on the right concern words with readable
prefixes or their representatives. There is no global kernel hypothesis. -/
structure Certificate (C : Chart m D.Can) (cap : ℕ := 62) : Prop where
  selected : D.Rel = Selection.nextRel T k
  definition_eq : ∀ W, D.can W = (C.eval W).val
  checks : C.Checks (setData T D).toTower (k+1)
  sound : C.Sound (setData T D).toTower Subtype.val (k+1)
  reflect : C.Reflects Subtype.val
  output : ∀ q : D.Can, q.val ∈ T.Can k ∧ Fits (roots D n) (n+cap) q.val
  small : ∀ A ∈ T.Can k, Fits (roots D n) (n-104) A →
    Readable C.ok A ∧ (C.F A).val = A
  nonempty : ∀ A ∈ T.Can k, Fits (roots D n) (n+cap+40) A →
    (∃ X ∈ D.Can, ∃ U, U <:+: X ∧ A = T.can k U) → A ≠ [] →
    ∃ B, Readable C.ok B ∧ (setData T D).toTower.cls (k+1) A = (setData T D).toTower.cls (k+1) B ∧ (C.F B).val ≠ []

variable {T D} {cap : ℕ} {C : Chart m D.Can}

theorem Certificate.choice (h : Certificate T D C cap) : LocalGeometry.Choice T D cap := by
  refine ⟨h.selected,?_,fun A ha => h.output ⟨A,ha⟩,?_,?_,?_,?_,?_⟩
  · intro W
    rw [h.definition_eq]
    exact (C.eval W).property
  · intro A ha
    rw [h.definition_eq, C.fixes (setData T D).toTower Subtype.val h.checks h.sound ⟨A,ha⟩]
  · intro A ha fit
    obtain ⟨r,e⟩ := h.small A ha fit
    rw [h.definition_eq,C.read _ r,e]
  · intro A
    rw [h.definition_eq,h.definition_eq]
    exact C.mirror (setData T D).toTower Subtype.val h.checks h.sound h.reflect A
  · intro A B
    rw [h.definition_eq,h.definition_eq]
    exact C.kernel (setData T D).toTower Subtype.val h.checks h.sound A B
  · intro A ha f shape ne
    obtain ⟨B,r,e,nb⟩ := h.nonempty A ha f shape ne
    rw [h.definition_eq,C.agree (setData T D).toTower h.checks e,C.read _ r]
    exact nb

theorem Certificate.canonical (h : Certificate T D C cap) (hn : 110 ≤ n) :
    Step.Canonical T D := LocalGeometry.canonical T D hn h.choice

end Burnside253.Action
end

-- Burnside253/Halves
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Testing new relators by a single anchored insertion between two
bounded old canonical words. -/
namespace Burnside253.Action
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 LocalGeometry
variable {m n k : ℕ} {Q : Type} (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
variable (hn : 110 ≤ n) (sel : D.Rel = Selection.nextRel T k)
variable {a W P S A : Wd m}

def Core (Y : Wd m) : Prop :=
  Y ∈ T.Can k ∧ Fits (roots D n) (n+41) Y

include hn sel in
theorem half_bound (ha : Selection.Root T k a)
    (hin : P <:+: (List.replicate n a).flatten)
    (short : 2*P.length ≤ (n+1)*a.length) : Core T D (T.can k P) := by
  refine ⟨T.toTower.can_mem k le_rfl _,?_⟩
  obtain ⟨A,hA,inc⟩ := ha.long
  have sub := hin.trans ((S41.pow_prefix_pow a (show n ≤ 10*n by omega)).isInfix.trans inc)
  apply subword_selected T D (by omega) sel hA sub (q := n+1) (by omega)
  let U := (setData T D).toTower
  have hnew : U.Rel (k+1) = Selection.nextRel T k := (setData_rel_succ T D).trans sel
  let L := towerLines U hn (selected_ih3 T D (by omega) sel)
    (RootOverlap.ofSelection U (by omega) hnew)
  have ha' : a ∈ Rt U (k+1) := by
    change (List.replicate n a).flatten ∈ U.Rel (k+1)
    rw [hnew,Selection.root_iff (by omega)]
    exact ha
  intro b hb u hu fu
  by_cases large : 11*min a.length b.length ≤ u.length
  · have ra : L.read a.length u := ⟨a,ha',rfl,n,hu.trans hin⟩
    have rb : L.read b.length u := ⟨b,by rw [rt_eq T D]; exact hb,rfl,fu⟩
    rw [← L.overlap ra rb large]
    have := hu.length_le
    omega
  · have := Nat.mul_le_mul_right b.length (show 22 ≤ n+1 by omega)
    omega

include hn sel in
theorem half_read {C : Chart m Q} (ok : ∀ Z, Core T D (T.can k Z) → C.ok Z)
    (ha : Selection.Root T k a) (hin : P <:+: (List.replicate n a).flatten)
    (short : 2*P.length ≤ (n+1)*a.length) : Readable C.ok P := by
  intro V h
  exact ok _ (half_bound T D hn sel ha (h.isInfix.trans hin) (by have := h.length_le; omega))

/- The long part of the relator survives literally, and the new left
context represents the original left context in the old quotient. -/
include hn sel in
theorem anchor (ha : Selection.Root T k a) (e : (List.replicate n a).flatten = P ++ S)
    (long : n*a.length ≤ 2*P.length+a.length) :
    ∃ B V X G Y : Wd m, P = B ++ V ++ X ∧ T.can k P = G ++ V ++ Y ∧
      T.toTower.cls k B = T.toTower.cls k G ∧
      (n-41)*a.length ≤ 2*V.length := by
  let U := (setData T D).toTower
  have h3 := selected_ih3 T D (by omega) sel
  have hnew : U.Rel (k+1) = Selection.nextRel T k := (setData_rel_succ T D).trans sel
  have ar : a ∈ Rt U (k+1) := by
    change (List.replicate n a).flatten ∈ U.Rel (k+1)
    rw [hnew,Selection.root_iff (by omega)]
    exact ha
  have pl := ha.prim.length_pos
  have big := Nat.mul_le_mul_right a.length hn
  have fP : FracPower a P := ⟨n,[],S,e.symm⟩
  have short {Z X : Wd m} (hZ : U.Free k Z) (sub : X <:+: Z) (px : X <:+: P) :
      X.length < 10*a.length :=
    Sec72.Free.bnd (rt_rot _ h3) ar ((tfree_iff _ _ _).mp hZ) X sub (S44.frac_infix fP px)
  obtain ⟨A,hA,inc⟩ := ha.long
  have sub : P <:+: A := (show P <+: (List.replicate n a).flatten from ⟨S,e.symm⟩).isInfix.trans
    ((S41.pow_prefix_pow a (show n ≤ 10*n by omega)).isInfix.trans inc)
  obtain ⟨L,Rr,eA⟩ := sub
  have can : A ∈ U.Can k := by rw [setData_Can_of_le T D le_rfl];exact hA
  have hs := U.sideFree_zero k h3
  obtain ⟨P₀,X,F,t,e₁,e₂⟩ := (setData T D).ih12 k le_rfl A (L++P) can ⟨Rr,eA⟩
  obtain ⟨fd,_,_⟩ := hs X [] F t
  rcases List.append_eq_append_iff.mp e₁ with ⟨M,ep,eu⟩|⟨Z,_,ed⟩
  · have cand : L ++ (M++F) ∈ U.Can k := by
      have h := U.can_mem k le_rfl (L++P)
      rw [e₂,ep,List.append_assoc] at h
      exact h
    obtain ⟨B,G,W,s,e₃,e₄⟩ := U.ih12_suffix (setData T D).ih7 (setData T D).ih12 (i := k)
      le_rfl cand (List.suffix_append _ _)
    obtain ⟨_,fb,_⟩ := hs [] B G s
    have df := U.triAt_cls t
    have bg := U.triAt_cls s
    rw [U.cls_nil,mul_one] at df
    rw [U.cls_nil,one_mul] at bg
    have eq : U.can k P = U.can k (M++F) := by
      apply (U.cls_eq_iff le_rfl).mp
      rw [eu,U.cls_append,U.cls_append,df]
    have xlen := short fd List.infix_rfl (show X <:+: P from ⟨M,[],by rw [eu,List.append_nil]⟩)
    have plen := congrArg List.length eu
    rw [List.length_append] at plen
    rcases List.append_eq_append_iff.mp e₃ with ⟨Z,eb,_⟩|⟨V,em,ew⟩
    · have := short fb ⟨[],Z,eb.symm⟩ (show M <:+: P from ⟨[],X,eu.symm⟩)
      omega
    · have blen := short fb List.infix_rfl (show B <:+: P from
        ⟨[],V++X,by rw [eu,em,List.nil_append,List.append_assoc]⟩)
      have hmv := congrArg List.length em
      rw [List.length_append] at hmv
      refine ⟨B,V,X,G,F,by rw [eu,em],?_,?_,by rw [Nat.sub_mul];omega⟩
      · rw [← setData_can_of_le T D le_rfl,eq,e₄,ew,List.append_assoc]
      · exact (T.toTower.cls_eq_iff le_rfl).mpr (by
          rw [← setData_can_of_le T D le_rfl]; exact (U.cls_eq_iff le_rfl).mp bg)
  · have := short fd (show P <:+: X from ⟨Z,[],by rw [List.append_nil,ed]⟩) List.infix_rfl
    omega

/-- F is unchanged by insertion of the inverse relator at an anchor
of at least (n-41)/2 periods between two words in the core. -/
def Anchored (C : Chart m Q) : Prop :=
  ∀ (G V Y Z b : Wd m), Selection.Root T k b →
    V <+: (List.replicate n b).flatten → (n-41)*b.length ≤ 2*V.length →
    Core T D (G++V++Y) → Core T D Z →
    T.can k (G ++ FreeGroup.invRev (List.replicate n b).flatten ++ V ++ Y) = Z →
    C.F (G++V++Y) = C.F Z

include hn sel in
theorem selected_split {C : Chart m Q} (ok : ∀ Z, Core T D (T.can k Z) → C.ok Z)
    (old : ∀ Z, C.F Z = C.F (T.can k Z)) (turn : Anchored T D C)
    (ha : Selection.Root T k a) : C.Split (List.replicate n a).flatten := by
  let W := (List.replicate n a).flatten
  let P := W.take (W.length/2)
  let S := W.drop (W.length/2)
  have e : (List.replicate n a).flatten = P++S := (List.take_append_drop _ _).symm
  have lens : n*a.length ≤ 2*P.length + a.length ∧
      2*P.length ≤ (n+1)*a.length ∧ 2*(FreeGroup.invRev S).length ≤ (n+1)*(FreeGroup.invRev a).length := by
    have := ha.prim.length_pos
    simp only [P,S,W,List.length_take,List.length_drop,FreeGroup.invRev_length,
      length_flatten_replicate,Nat.add_mul,one_mul]
    omega
  have hp : P <:+: (List.replicate n a).flatten := ⟨[],S,e.symm⟩
  have hs : FreeGroup.invRev S <:+: (List.replicate n (FreeGroup.invRev a)).flatten := by
    rw [← S41.invRev_pow,e,FreeGroup.invRev_append]
    exact List.infix_append_left
  have hi := ha.inverse le_rfl
  refine ⟨P,S,e,half_read T D hn sel ok ha hp lens.2.1, half_read T D hn sel ok hi hs lens.2.2,?_⟩
  obtain ⟨B,V,X,G,Y,hP,hG,hB,hv⟩ := anchor T D hn sel ha e lens.1
  have hrot : V++X++S++B ∈ Selection.nextRel T k := by
    have w : W ∈ (setData T D).Rel (k+1) := by rw [setData_rel_succ,sel]; exact ⟨a,ha,rfl⟩
    have step := (selected_ih3 T D (by omega) sel).2.1 W w B.length
    have ew : W = B ++ (V++X++S) := by
      unfold W; rw [e,hP]; simp only [List.append_assoc]
    rw [ew,List.rotate_append_length_eq,setData_rel_succ,sel] at step
    exact step
  obtain ⟨b,hb,eb⟩ := hrot
  have eq : b.length = a.length := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < n by omega)
    have r := congrArg List.length eb
    have q := congrArg List.length e
    rw [hP] at q
    simp only [List.length_append,length_flatten_replicate] at r q
    omega
  have hV : V <+: (List.replicate n b).flatten :=
    ⟨X++S++B, by rw [← eb];simp only [List.append_assoc]⟩
  have hc := half_bound T D hn sel ha hp lens.2.1
  rw [old P,old (FreeGroup.invRev S),hG]
  rw [hG] at hc
  apply turn G V Y _ b hb hV (by rw [eq]; exact hv) hc (half_bound T D hn sel hi hs lens.2.2)
  apply (T.toTower.cls_eq_iff le_rfl).mp
  have tail : T.toTower.cls k V * T.toTower.cls k Y =
      T.toTower.cls k V * T.toTower.cls k X := by
    have h := T.toTower.cls_can le_rfl P
    rw [hG,hP] at h
    simp only [T.toTower.cls_append,hB,mul_assoc] at h
    exact mul_left_cancel h
  rw [← eb]
  simp only [T.toTower.cls_append,T.toTower.cls_invRev,hB,mul_assoc,tail]
  group

end Burnside253.Action
end

-- Burnside253/BaseTurn
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The bounded domain and a based insertion. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind Action LocalGeometry
variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
local notation "Letter" => Fin m × Bool

def Strip (q : ℕ) (A : Wd m) : Prop :=
  A ∈ T.Can k ∧ Fits (roots D n) (n+q) A

theorem strip_inv (hn : 110 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    {A : Wd m} {q : ℕ} (h : Strip T D q A) : Strip T D q (FreeGroup.invRev A) := by
  refine ⟨T.invRev_mem_can le_rfl h.1,?_⟩
  intro a ha u hu fu
  have ia : FreeGroup.invRev a ∈ roots D n := by
    unfold roots at ha ⊢
    simp only [Set.mem_ofPred_eq,sel,Selection.root_iff (show 1 ≤ n by omega)] at ha ⊢
    exact ha.inverse le_rfl
  simpa only [FreeGroup.invRev_length] using
    h.2 _ ia _ (infix_invRev hu) (fracPower_invRev fu)

def Insertion (c : ℕ) (A B : Wd m) : Prop :=
  ∃ L V Y a : Wd m, A = L++V++Y ∧ Selection.Root T k a ∧
    V <+: (List.replicate n a).flatten ∧ (n-c)*a.length ≤ 2*V.length ∧
    T.can k (L++FreeGroup.invRev (List.replicate n a).flatten++V++Y) = B

end Burnside253.Paths
end

-- Burnside253/Last
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! The extreme image lemma (aal:last). We only need the order of the
starts, and only 21 periods of the extreme image. The proof works with
arbitrary short suffix replacements. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows

variable {α : Type} {S : Family α} {w : List α} {m n k q : ℕ}

/-- A long maximal reading has a controlled maximal reading beginning
at least as far to the right. It may itself be the witness. -/
def Last (S : Family α) (n : ℕ) (w : List α) : Prop :=
  ∀ x s e, S.current x → Run w x s e → s + 95*x.p < e →
    ∃ y a b, S.current y ∧ Run w y a b ∧ s ≤ a ∧ a + 21*y.p ≤ b ∧
      2*(b-a) ≤ (n+62)*y.p

/-- Sufficient conditions on the list of marked maximal images.
No condition on the ends of earlier marks is used. -/
theorem Last.of_marks (mark : Line α → ℕ → ℕ → Prop)
    (cover : ∀ x s e, S.current x → Run w x s e → s + 95*x.p < e → mark x s e)
    (endmark : (∀ x s e, ¬ mark x s e) ∨
      ∃ y a b, S.current y ∧ Run w y a b ∧ mark y a b ∧
        (∀ x s e, mark x s e → s ≤ a) ∧ a + 32*y.p < b ∧
        2*(b-a) ≤ (n+62)*y.p) : Last S n w := by
  intro x s e hx run len
  have h := cover x s e hx run len
  rcases endmark with none | ⟨y,a,b,hy,r,_,order,large,small⟩
  · exact (none _ _ _ h).elim
  · exact ⟨_,_,_,hy,r,order _ _ _ h,by omega,small⟩

/-- Literal version. The mark predicate depends only on the endpoints
in the ambient word. Both conversions between maximal runs and MaxOcc
use the original positions, even for repeated identical subwords. -/
theorem Last.of_occurrences {D : Roots α} {C : RankCtx α} (eqRoots : D.set = C.Root)
    (mark : ℕ → ℕ → Prop)
    (cover : ∀ L M R b, w = L++M++R → C.MaxOcc L M R → b ∈ C.Root →
      FracPower b M → 95*b.length < M.length → mark L.length (L.length+M.length))
    (endmark : (∀ s e, ¬ mark s e) ∨
      ∃ L M R b, w = L++M++R ∧ C.MaxOcc L M R ∧ b ∈ C.Root ∧ FracPower b M ∧
        mark L.length (L.length+M.length) ∧ (∀ s e, mark s e → s ≤ L.length) ∧
        21*b.length ≤ M.length ∧ 2*M.length ≤ (n+62)*b.length) :
    Last D.family n w := by
  intro x s e hx run len
  have run' : Run w x s (s+(e-s)) := by rw [show s+(e-s)=e by omega]; exact run
  obtain ⟨L,M,R,b,eq,left,mid,hb,per,frac,occ⟩ :=
    split_run eqRoots hx run' (by omega)
  have h := cover L M R b eq occ hb frac (by omega)
  rcases endmark with none | ⟨P,U,Q,c,out,om,hc,fc,_,order,large,small⟩
  · exact (none _ _ h).elim
  obtain ⟨y,hy,py,ry⟩ := run_of_maxOcc eqRoots om hc fc
  have start := order _ _ h
  rw [← out] at ry
  exact ⟨_,_,_,hy,ry,by omega,by omega,by rw [py,Nat.add_sub_cancel_left]; exact small⟩

/-- A common cut. An image of length at least 21 periods reaches back
at least eleven periods from the cut if its tail costs at most ten.
This identifies the actual phased line, not merely its period. -/
theorem Last.suffix {x : Line α} {s t : ℕ} (last : Last S n w)
    (hx : S.current x) (rd : Reads w x s t) (long : s + 95*x.p < t)
    (tail : ∀ y a b, S.current y → Run w y a b → b ≤ max t a + 10*y.p) :
    2*(t-s) ≤ (n+62)*x.p := by
  obtain ⟨l,r,hl,hr,run⟩ := Windows.maximal rd
  obtain ⟨y,a,b,hy,ry,order,large,small⟩ := last x l r hx run (by omega)
  have endbound := tail y a b hy ry
  have pos := y.pos
  have span : a+11*y.p ≤ min t b := by omega
  have match' : Match y x a (min t b-a) :=
    ry.common run.toReads le_rfl order (by omega) (by omega)
  have eq : y = x := by
    by_contra ne
    have := (Geometry.overlap hy hx ne match').1
    omega
  subst y
  have same := ry.coincide run (by omega) (by omega)
  omega

variable {R : Roots (Fin m × Bool)} {P U V : Wd m}

/-- Bound the part of an actual occurrence which lies after the cut,
even if the occurrence starts after the cut. -/
theorem tail_bound_at {d : ℕ} (hU : Fits R.set (2*d) U) :
    ∀ y a b, R.family.current y → Run (P++U) y a b → b ≤ max P.length a + d*y.p := by
  rintro _ a b ⟨c,hc,r,rfl⟩ run
  change b ≤ max P.length a + d*c.length
  let lo := max P.length a
  by_cases h : lo ≤ b
  · let M := (U.drop (lo-P.length)).take (b-lo)
    have endb := run.bound
    rw [List.length_append] at endb
    have len : M.length = b-lo := by
      simp only [M,List.length_take,List.length_drop]
      unfold lo at *
      omega
    have sub : M <:+: U :=
      (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
    have frac : FracPower c M := by
      apply fracPower_of_letters (R.primitive _ hc).length_pos (ρ := r+lo)
      intro j hj
      rw [len] at hj
      unfold M
      rw [List.getElem?_take_of_lt hj,List.getElem?_drop,
        show lo-P.length+j = lo+j-P.length by unfold lo; omega,
        ← List.getElem?_append_right (l₁ := P) (by unfold lo; omega),
        run.at_pos _ (by unfold lo; omega) (by omega),lineOf_pw,Nat.add_assoc]
    have bd := hU _ hc _ sub frac
    rw [Nat.mul_assoc] at bd
    omega
  · unfold lo at h
    omega

theorem tail_bound (hU : Fits R.set 20 U) :
    ∀ y a b, R.family.current y → Run (P++U) y a b → b ≤ max P.length a + 10*y.p := 
  tail_bound_at (d:=10) hU

/-- The old prefix at the cut cannot end in an uncontrolled power. -/
theorem suffix_fit (hn : 128 ≤ n) (last : Last R.family n (P++U))
    (hU : Fits R.set 20 U) {a X : Wd m} (ha : a ∈ R.set)
    (suf : X <:+ P) (fx : FracPower a X) : 2*X.length ≤ (n+62)*a.length := by
  by_cases long : 95*a.length < X.length
  · obtain ⟨L,rfl⟩ := suf
    obtain ⟨r,h⟩ := (frac_iff (R.primitive a ha) L X U).mp fx
    have cur : R.family.current (lineOf a (R.primitive a ha) r) := ⟨a,ha,r,rfl⟩
    have res := last.suffix cur h
      (by change L.length + 95*a.length < L.length + X.length; omega)
      (by simpa only [List.length_append] using tail_bound (P := L++X) hU)
    rwa [Nat.add_sub_cancel_left] at res
  · have := Nat.mul_le_mul_right a.length (show 190 ≤ n+62 by omega)
    omega

/-- Arbitrary replacement of a suffix. Neither canonicity of the output
nor any quotient equality is needed for this estimate. -/
theorem replace_tail (hn : 128 ≤ n) (last : Last R.family n (P++U))
    (hP : Fits R.set q P) (hU : Fits R.set 20 U) (hV : Fits R.set 20 V) :
    Fits R.set (max q (n+82)) (P++V) := by
  intro a ha X hin fx
  obtain ⟨s,t,e⟩ := hin
  rw [List.append_assoc] at e
  rcases List.append_eq_append_iff.mp e with ⟨B,ep,ex⟩ | ⟨C,_,ev⟩
  · rcases List.append_eq_append_iff.mp ex with ⟨C,eb,_⟩ | ⟨Y,ex',ev⟩
    · exact (hP.mono (le_max_left _ _)) _ ha X ⟨s,C,by rw [ep,eb,List.append_assoc]⟩ fx
    · rw [ex'] at fx ⊢
      have hB := suffix_fit hn last hU ha (show B <:+ P from ⟨s,ep.symm⟩)
        (Sec72.fracPower_infix fx List.infix_append_left)
      have hY := hV a ha Y ⟨[],t,by rw [ev,List.nil_append]⟩
        (Sec72.fracPower_infix fx List.infix_append_right)
      have := Nat.mul_le_mul_right a.length (le_max_right q (n+82))
      rw [List.length_append]
      rw [Nat.add_mul] at hB this
      omega
  · exact (hV.mono (show 20 ≤ max q (n+82) by omega)) _ ha X
      ⟨C,t,by rw [ev,List.append_assoc]⟩ fx

variable (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) {A : Wd m}

/-- The actual selected root family, independent of the canonical map
to be built at the next rank. -/
def nextRoots (hn : 1 ≤ n) : Roots (Fin m × Bool) where
  set := {a | Selection.Root T k a}
  primitive := fun _ h => h.prim
  rotate := fun _ h => h.rotate hn le_rfl
  free := by
    intro y hy x hx sub
    exact hx.excludes hy ⟨0,by rw [List.rotate_zero]; exact sub⟩

theorem nextRoots_eq (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k) :
    (nextRoots T hn).set = roots D n := by
  ext a
  change Selection.Root T k a ↔ (List.replicate n a).flatten ∈ D.Rel
  rw [sel,Selection.root_iff hn]

theorem nextRoots_ctx (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k) :
    (nextRoots T hn).set = ((setData T D).toTower.ctxS (k+1) 10).Root :=
  (nextRoots_eq T D hn sel).trans (rt_eq T D).symm

theorem next_inv_fit (hn : 1 ≤ n) (h : Fits (nextRoots T hn).set q A) :
    Fits (nextRoots T hn).set q (FreeGroup.invRev A) := by
  intro a ha u hu fu
  have ia : FreeGroup.invRev a ∈ (nextRoots T hn).set := ha.inverse le_rfl
  have sub := infix_invRev hu
  simpa only [FreeGroup.invRev_length] using h _ ia _ sub (fracPower_invRev fu)

/-- Arbitrary replacement of a prefix in the selected root family. -/
theorem replace_head (hn : 128 ≤ n)
    (first : Last (nextRoots T (by omega)).family n (FreeGroup.invRev (U++P)))
    (hP : Fits (nextRoots T (by omega)).set q P)
    (hU : Fits (nextRoots T (by omega)).set 20 U)
    (hV : Fits (nextRoots T (by omega)).set 20 V) :
    Fits (nextRoots T (by omega)).set (max q (n+82)) (V++P) := by
  rw [FreeGroup.invRev_append] at first
  have h := replace_tail hn first (next_inv_fit T (by omega) hP)
    (next_inv_fit T (by omega) hU) (next_inv_fit T (by omega) hV)
  simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev] using
    next_inv_fit T (by omega) h

/-- The strip itself is preserved for q ≥ 82. -/
theorem post_last (hn : 128 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (ha : Strip T D q A) (last : Last (nextRoots T (by omega)).family n A)
    (x : Fin m × Bool) : Strip T D (max q 82) (T.can k (A++[x])) := by
  obtain ⟨P,U,V,e,out,hU,hV⟩ := tails T D (by omega) sel ha.1 x
  refine ⟨T.toTower.can_mem _ le_rfl _,?_⟩
  have hP := ha.2
  rw [e] at last hP
  have he := nextRoots_eq T D (by omega) sel
  rw [← he] at hU hV hP
  rw [out,← he,show n+max q 82 = max (n+q) (n+82) by omega]
  exact replace_tail hn last (hP.infix List.infix_append_left) hU hV

theorem post_last_84 (hn : 128 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (ha : Strip T D 83 A) (last : Last (nextRoots T (by omega)).family n A)
    (x : Fin m × Bool) : Strip T D 84 (T.can k (A++[x])) := by
  have h := post_last T D hn sel ha last x
  exact ⟨h.1,h.2.mono (by omega)⟩

/-- The left-end version uses the same condition on the inverse word. -/
theorem pre_last (hn : 128 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (ha : Strip T D q A)
    (first : Last (nextRoots T (by omega)).family n (FreeGroup.invRev A))
    (x : Fin m × Bool) : Strip T D (max q 82) (T.can k (x::A)) := by
  let y : Fin m × Bool := (x.1,!x.2)
  have h := strip_inv T D (by omega) sel
    (post_last T D hn sel (strip_inv T D (by omega) sel ha) first y)
  have hy : FreeGroup.invRev [y] = [x] := by
    change [(x.1,!(!x.2))] = [x]
    simp
  rw [← T.ih7 k le_rfl,FreeGroup.invRev_append,FreeGroup.invRev_invRev,hy] at h
  exact h

end Burnside253.Paths
end

-- Burnside253/Turn
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Realizing a based insertion on an actual maximal occurrence. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry BurnsideOdd.S72

/-- Extend on both sides, keeping the *position* of the initial reading.
Maximality quantifies over the entire root family. -/
theorem extend_occ {α : Type} (C : RankCtx α) (L V Y : List α) (h : C.IsFrac V) :
    ∃ X P Q Z, L = X++P ∧ Y = Q++Z ∧ C.MaxOcc X (P++V++Q) Z := by
  classical
  by_cases done : C.MaxOcc L V Y
  · exact ⟨L,[],[],Y,by simp,by simp,by simpa⟩
  have bad : ¬ ∀ x y L₀ R₀, L = L₀ ++ x → Y = y ++ R₀ → C.IsFrac (x ++ V ++ y) →
      x = [] ∧ y = [] := fun ht => done ⟨h,ht⟩
  push Not at bad
  obtain ⟨x,y,L₀,R₀,hx,hy,hf,ne⟩ := bad
  have lt : L₀.length+R₀.length < L.length+Y.length := by
    rw [hx,hy,List.length_append,List.length_append]
    by_contra! nge
    have xe := List.eq_nil_of_length_eq_zero (show x.length = 0 by omega)
    exact ne xe (List.eq_nil_of_length_eq_zero (by omega))
  obtain ⟨X,P,Q,Z,hl,hr,hm⟩ := extend_occ C L₀ (x++V++y) R₀ hf
  exact ⟨X,P++x,y++Q,Z,by rw [hx,hl,List.append_assoc],by rw [hy,hr,List.append_assoc],
    by simpa only [List.append_assoc] using hm⟩
termination_by L.length+Y.length

variable {m n k c q : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)

def FullTurn (c : ℕ) (A B : Wd m) : Prop :=
  ∃ L U R a S : Wd m, A = L++U++R ∧ Selection.Root T k a ∧
    ((setData T D).toTower.ctxS (k+1) 10).MaxOcc L U R ∧ U++S = (List.replicate n a).flatten ∧
    (n-c)*a.length ≤ 2*U.length ∧ T.can k (L++FreeGroup.invRev S++R) = B

variable {T D} {A B a V L Y : Wd m}

theorem at_root (sel : D.Rel = Selection.nextRel T k) (hn : 1 ≤ n) :
    a ∈ ((setData T D).toTower.ctxS (k+1) 10).Root ↔ Selection.Root T k a := by
  change (List.replicate n a).flatten ∈ (setData T D).Rel (k+1) ↔ _
  rw [setData_rel_succ,sel,Selection.root_iff hn]

theorem coincident {a b V : Wd m} (ha : Selection.Root T k a)
    (hb : Selection.Root T k b)
    (pa : V <+: (List.replicate n a).flatten)
    (pb : V <+: (List.replicate n b).flatten)
    (len : 11*a.length ≤ V.length) : a = b := by
  by_contra ne
  rcases le_total a.length b.length with le|le
  · have := (Selection.same_overlap ha hb ne le pa pb).1
    omega
  · have := (Selection.same_overlap hb ha (Ne.symm ne) le pb pa).1
    omega

theorem based_eq (T : TowerFull m n 10 0 (k : ℕ∞)) (X P V Q S Z : Wd m) :
    T.can k ((X++P)++FreeGroup.invRev (V++Q++S++P)++V++(Q++Z)) =
    T.can k (X++FreeGroup.invRev S++Z) := by
  apply (T.toTower.cls_eq_iff le_rfl).mp
  simp only [T.toTower.cls_append,T.toTower.cls_invRev]
  group

theorem realize (sel : D.Rel = Selection.nextRel T k)
    (hc : c+22 ≤ n) (hq : q ≤ n)
    (ha : Strip T D q A) (ins : Insertion T c A B) : FullTurn T D c A B := by
  obtain ⟨L,V,Y,a,rfl,ra,hv,lv,rfl⟩ := ins
  have hn : 1 ≤ n := by omega
  have len : 11*a.length ≤ V.length := by
    have := Nat.mul_le_mul_right a.length (show 22 ≤ n-c by omega)
    omega
  obtain ⟨X,P,Q,Z,rfl,rfl,hm⟩ := extend_occ ((setData T D).toTower.ctxS (k+1) 10) L V Y
    ⟨a,(at_root sel hn).mpr ra,n,hv.isInfix⟩
  obtain ⟨b,hb,hf⟩ := hm.1
  have rb := (at_root sel hn).mp hb
  obtain ⟨j,M,pre⟩ := S44b.frac_prefix_rot rb.prim.length_pos hf
  have rb' := rb.rotate hn le_rfl j
  have eqA : X++P++V++(Q++Z) = X++(P++V++Q)++Z := by simp [List.append_assoc]
  have inc : P++V++Q <:+: X++P++V++(Q++Z) := ⟨X,Z,eqA.symm⟩
  have bound := ha.2 _ (show b ∈ roots D n by
    change (List.replicate n b).flatten ∈ D.Rel
    rw [sel]; exact ⟨b,rb,rfl⟩) _ inc hf
  have pre' : P++V++Q <+: (List.replicate n (b.rotate j)).flatten := by
    apply S44b.prefix_pow_comparable pre (List.prefix_refl _)
    rw [length_flatten_replicate,List.length_rotate]
    have := Nat.mul_le_mul_right b.length hq
    rw [Nat.add_mul] at bound
    omega
  obtain ⟨S,hs⟩ := pre'
  have rot : V++Q++S++P = (List.replicate n ((b.rotate j).rotate P.length)).flatten := by
    rw [← L515.pow_rotate rb'.prim.length_pos n P.length,← hs,
      List.append_assoc P V Q,List.append_assoc P (V++Q) S,List.rotate_append_length_eq]
  have e := coincident ra (rb'.rotate hn le_rfl P.length) hv
    (by rw [← rot];exact ⟨Q++S++P,by simp [List.append_assoc]⟩) len
  have per := congrArg List.length e
  rw [List.length_rotate] at per
  refine ⟨X,P++V++Q,Z,_,S,eqA,rb',hm,hs,?_,?_⟩
  · rw [← per,List.length_append,List.length_append]; omega
  · rw [e,← rot,based_eq]

theorem forget (turn : FullTurn T D c A B) : Insertion T c A B := by
  obtain ⟨L,U,R,a,S,rfl,ra,_,eq,len,rfl⟩ := turn
  refine ⟨L,U,R,a,rfl,ra,⟨S,eq⟩,len,?_⟩
  rw [← eq]
  apply (T.toTower.cls_eq_iff le_rfl).mp
  simp only [T.toTower.cls_append,T.toTower.cls_invRev]
  group

theorem insert_class (sel : D.Rel = Selection.nextRel T k) (ins : Insertion T c A B) :
    (setData T D).toTower.cls (k+1) B = (setData T D).toTower.cls (k+1) A := by
  obtain ⟨L,V,Y,a,rfl,ra,_,_,rfl⟩ := ins
  let U := (setData T D).toTower
  have old (Z : Wd m) : U.cls (k+1) (T.can k Z) = U.cls (k+1) Z :=
    Eq.symm (QuotientGroup.eq.mpr (old_subgroup T D (T.toTower.can_equiv le_rfl _)))
  have e : U.cls (k+1) (List.replicate n a).flatten = 1 := by
    apply (U.cls_eq_one_iff _ _).mpr
    have h : (List.replicate n a).flatten ∈ U.Rel (k+1) := by
      rw [show U.Rel (k+1) = Selection.nextRel T k from (setData_rel_succ T D).trans sel]
      exact ⟨a,ra,rfl⟩
    exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨k+1,le_rfl,h⟩)
  rw [old]
  simp only [Tower.cls_append,Tower.cls_invRev,e,inv_one,mul_one]
  rfl

/-- The complementary segment survives old-rank normalization with loss
strictly less than twenty periods. The old triangles also give a reverse
insertion, with a root in the phase of the surviving segment. -/
theorem reverse_core (sel : D.Rel = Selection.nextRel T k)
    (hc : c+20 ≤ n) (hq : q+40 ≤ n)
    (ha : Strip T D q A) (turn : FullTurn T D c A B) :
    ∃ L U R a S X V Y b : Wd m,
      A = L++U++R ∧ Selection.Root T k a ∧ U++S = (List.replicate n a).flatten ∧
      (n-c)*a.length ≤ 2*U.length ∧ T.can k (L++FreeGroup.invRev S++R) = B ∧
      B = X++V++Y ∧ Selection.Root T k b ∧ b.length = a.length ∧
      V <+: (List.replicate n b).flatten ∧
      n*a.length < U.length + V.length + 20*a.length ∧
      T.can k (X++FreeGroup.invRev (List.replicate n b).flatten++V++Y) = A := by
  obtain ⟨L,U,R,a,S,rfl,ra,hm,eq,len,rfl⟩ := turn
  let T' := setData T D
  have hn : 1 ≤ n := by omega
  have h3 := selected_ih3 T D hn sel
  have hs := T'.toTower.sideFree_zero k h3
  have ar := (at_root sel hn).mpr ra
  have ar' : (List.replicate n a).flatten ∈ T'.Rel (k+1) := ar
  have ac : L++U++R ∈ T'.Can k := by rw [setData_Can_of_le T D le_rfl]; exact ha.1
  have l₁ : 10*a.length ≤ U.length := by
    have := Nat.mul_le_mul_right a.length (show 20 ≤ n-c by omega)
    omega
  have l₂ : U.length+2*(10*a.length) ≤ n*a.length := by
    have r : a ∈ roots D n := by rw [← rt_eq T D]; exact ar
    have bound := ha.2 a r U ⟨L,R,rfl⟩ ⟨n,(show U <+: _ from ⟨S,eq⟩).isInfix⟩
    have := Nat.mul_le_mul_right a.length hq
    rw [Nat.add_mul] at bound this
    omega
  obtain ⟨L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',hl,hr,ev,out,_,td,te⟩ :=
    T'.lemma_4_25_tw le_rfl h3 hs ar' ac
      (fun l x ex f => by
        have bad := (hm.2 [x] [] l R ex rfl ⟨a,ar,by simpa using f⟩).1
        contradiction)
      (fun r x ex f => by
        have bad := (hm.2 [] [x] L r (by simp) ex ⟨a,ar,by simpa using f⟩).2
        contradiction) eq l₁ l₂
  rw [setData_can_of_le T D le_rfl] at out
  have ri := ra.inverse le_rfl
  have inv : (List.replicate n (FreeGroup.invRev a)).flatten =
      d₂++V++e₁++FreeGroup.invRev U := by
    rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,ev]
  let b := (FreeGroup.invRev a).rotate d₂.length
  have bpow : (List.replicate n b).flatten = V++e₁++FreeGroup.invRev U++d₂ := by
    unfold b
    rw [← L515.pow_rotate ri.prim.length_pos n d₂.length,inv]
    simp only [List.append_assoc]
    rw [List.rotate_append_length_eq]
    simp only [List.append_assoc]
  have invrt : FreeGroup.invRev a ∈ Rt T'.toTower (k+1) := (at_root sel hn).mpr ri
  have fv : FracPower (FreeGroup.invRev a) (d₂++V++e₁) :=
    ⟨n,[],FreeGroup.invRev U,inv.symm⟩
  have short {J : Wd m} (fj : T'.toTower.Free k J) (sub : J <:+: d₂++V++e₁) :
      J.length < 10*a.length := by
    have h := Sec72.Free.bnd (rt_rot _ h3) invrt ((tfree_iff _ _ _).mp fj)
      J List.infix_rfl (Sec72.fracPower_infix fv sub)
    rwa [FreeGroup.invRev_length] at h
  have ld := short (hs _ _ _ td).2.1 (List.infix_append_left.trans List.infix_append_left)
  have le := short (hs _ _ _ te).1 List.infix_append_right
  refine ⟨L,U,R,a,S,L'++d₃,V,e₃++R',b,rfl,ra,eq,len,rfl,by rw [out,List.append_assoc (L'++d₃++V)],
    ri.rotate hn le_rfl _,by simp [b],?_,?_,?_⟩
  · rw [bpow]; exact ⟨e₁++FreeGroup.invRev U++d₂,by simp [List.append_assoc]⟩
  · have h := congrArg List.length inv
    simp only [length_flatten_replicate,FreeGroup.invRev_length,List.length_append] at h
    omega
  · have ed := T'.toTower.triAt_cls td
    have ee := T'.toTower.triAt_cls te
    rw [← T.ih6 k le_rfl _ ha.1,← setData_can_of_le T D le_rfl]
    apply (T'.toTower.cls_eq_iff le_rfl).mp
    rw [hl,hr,bpow]
    simp only [T'.toTower.cls_append,T'.toTower.cls_invRev,← ed,← ee]
    group


/-- In one direction the edge has a reading of at least H−10 periods. -/
theorem orient (sel : D.Rel = Selection.nextRel T k)
    (hc : c+20 ≤ n) (hq : q+40 ≤ n)
    (ha : Strip T D q A) (turn : FullTurn T D c A B) :
    Insertion T 20 A B ∨ Insertion T 20 B A := by
  obtain ⟨L,U,R,a,S,X,V,Y,b,ea,ra,eq,_,eb,ev,rb,lb,pv,lt,ret⟩ :=
    reverse_core sel hc hq ha turn
  by_cases big : (n-20)*a.length ≤ 2*U.length
  · left
    refine ⟨L,U,R,a,ea,ra,⟨S,eq⟩,big,?_⟩
    rw [← eb,← eq]
    apply (T.toTower.cls_eq_iff le_rfl).mp
    simp only [T.toTower.cls_append,T.toTower.cls_invRev]
    group
  · right
    refine ⟨X,V,Y,b,ev,rb,pv,?_,ret⟩
    rw [lb,Nat.sub_mul]
    rw [Nat.sub_mul] at big
    omega

theorem insertion_source (hc : c < n) (ins : Insertion T c A B) : A ≠ [] := by
  obtain ⟨L,V,Y,a,rfl,ra,_,len,_⟩ := ins
  have := Nat.mul_pos (show 0 < n-c by omega) ra.prim.length_pos
  intro e
  have eq := congrArg List.length e
  simp only [List.length_append,List.length_nil] at eq
  omega

theorem turn_target (sel : D.Rel = Selection.nextRel T k)
    (hc : c+20 ≤ n) (hq : q+40 ≤ n)
    (ha : Strip T D q A) (turn : FullTurn T D c A B) : B ≠ [] := by
  obtain ⟨L,U,R,a,S,X,V,Y,b,ea,ra,eq,_,_,ev,_,_,_,lt,_⟩ :=
    reverse_core sel hc hq ha turn
  have ar : a ∈ roots D n := by
    change (List.replicate n a).flatten ∈ D.Rel
    rw [sel]; exact ⟨a,ra,rfl⟩
  have bound := ha.2 _ ar U ⟨L,R,ea.symm⟩ ⟨n,(show U <+: _ from ⟨S,eq⟩).isInfix⟩
  have := Nat.mul_le_mul_right a.length hq
  rw [Nat.add_mul] at bound this
  intro bad
  rw [bad] at ev
  have ed := congrArg List.length ev
  simp only [List.length_append,List.length_nil] at ed
  omega

variable (T D)

/-- Both endpoints in the specified domain, at least eleven whole
periods on the starting side. -/
def Move (q : ℕ) (A B : Wd m) : Prop :=
  Strip T D q A ∧ Strip T D q B ∧ FullTurn T D (n-22) A B

def Connected (q : ℕ) := Relation.EqvGen (Move T D q)

variable {T D}

theorem invariant (sel : D.Rel = Selection.nextRel T k)
    (hq : q+40 ≤ n) (path : Connected T D q A B) :
    (setData T D).toTower.cls (k+1) B = (setData T D).toTower.cls (k+1) A ∧
    (A ≠ [] ↔ B ≠ []) := by
  induction path with
  | rel a b h =>
    have ins := forget h.2.2
    exact ⟨insert_class sel ins,iff_of_true (insertion_source (by omega) ins)
      (turn_target sel (by omega) hq h.1 h.2.2)⟩
  | refl => exact ⟨rfl,Iff.rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm,ih.2.symm⟩
  | trans _ _ _ _ _ ih ih' => exact ⟨ih'.1.trans ih.1,ih.2.trans ih'.2⟩

end Burnside253.Paths
end

-- Burnside253/Extension
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! A literal maximal extension of the residual of a type-two turn. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a b L P V Q R : Wd m}

theorem selected_axioms (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k) :
    ((setData T D).toTower.ctxS (k+1) 10).Axioms := by
  have h3 := selected_ih3 T D hn sel
  refine (setData T D).ctx_axioms_of_h46 (k+1) 10 (by omega) (by simp)
    hn le_rfl h3 ?_ ((setData T D).toTower.side_free_tau_zero hn _ (by omega) h3)
  intro x hx y hy sub
  exact ((at_root sel hn).mp hx).excludes ((at_root sel hn).mp hy)
    ⟨0,by rw [List.rotate_zero]; exact sub⟩

/-- A maximal extension may initially come with a different period and a
different phase. Align both readings at the start of V, then use the
overlap bound to identify the phased roots. The exponent N is unrestricted. -/
theorem align (hn : 1 ≤ n) (ha : Selection.Root T k a) (hb : Selection.Root T k b)
    (base : L++V++R = (List.replicate n a).flatten)
    (big : 11*a.length ≤ V.length) (fr : FracPower b (P++V++Q)) :
    ∃ N, P <:+ (List.replicate N a).flatten ++ L ∧
      Q <+: R ++ (List.replicate N a).flatten ∧
      FracPower a (P++V++Q) ∧ a.length = b.length := by
  obtain ⟨j,N,pre⟩ := S44b.frac_prefix_rot hb.prim.length_pos fr
  let c := b.rotate j
  have hc : Selection.Root T k c := hb.rotate hn le_rfl j
  have eq : V++R++(List.replicate N a).flatten++L =
      (List.replicate (n+N) (a.rotate L.length)).flatten := by
    rw [← L515.pow_rotate ha.prim.length_pos,flatten_replicate_add,← base]
    simp only [List.append_assoc]
    rw [List.rotate_append_length_eq]
    simp only [List.append_assoc]
  have pre' : P++V++Q <+: (List.replicate (n+N) c).flatten :=
    pre.trans (TowerFull.pow_prefix_le (by omega))
  obtain ⟨S,hs⟩ := pre'
  have eq' : V++Q++S++P = (List.replicate (n+N) (c.rotate P.length)).flatten := by
    rw [← L515.pow_rotate hc.prim.length_pos,← hs]
    simp only [List.append_assoc]
    rw [List.rotate_append_length_eq]
    simp only [List.append_assoc]
  have pa : V <+: (List.replicate (n+N) (a.rotate L.length)).flatten := by
    rw [← eq]; exact ⟨R++(List.replicate N a).flatten++L,by simp [List.append_assoc]⟩
  have pc : V <+: (List.replicate (n+N) (c.rotate P.length)).flatten := by
    rw [← eq']; exact ⟨Q++S++P, by simp [List.append_assoc]⟩
  have h₁ := ha.rotate hn le_rfl L.length
  have h₂ := hc.rotate hn le_rfl P.length
  have same : a.rotate L.length = c.rotate P.length := by
    by_contra ne
    rcases le_total (a.rotate L.length).length (c.rotate P.length).length with le|le
    · have := (Selection.same_overlap h₁ h₂ ne le pa pc).1
      simp only [List.length_rotate] at this; omega
    · have := (Selection.same_overlap h₂ h₁ (Ne.symm ne) le pc pa).1
      simp only [List.length_rotate] at this le; omega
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
  have fp : P <:+ (List.replicate (n+N) a).flatten++L := by
    rw [flatten_replicate_add,← base]
    exact ⟨L++(V++Q++S), by rw [List.append_assoc L,← eq];simp [List.append_assoc]⟩
  have fq' : Q <+: R++(List.replicate (n+N) a).flatten :=
    fq.trans ⟨(List.replicate n a).flatten,by rw [Nat.add_comm n N,flatten_replicate_add,List.append_assoc]⟩
  refine ⟨n+N,fp,fq',?_,len⟩
  obtain ⟨X,hX⟩ := fp
  obtain ⟨Y,hY⟩ := fq'
  refine ⟨(n+N)+n+(n+N),X,Y,?_⟩
  rw [flatten_replicate_add,flatten_replicate_add (n+N) n,← base]
  have e := congrArg₂ (fun u v : Wd m => u++V++v) hX hY
  simpa only [List.append_assoc] using e

variable {U S B X G Y : Wd m}

structure Ready (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (L U R a S : Wd m) : Prop where
  can : L++U++R ∈ T.Can k
  root : Selection.Root T k a
  maximal : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc L U R
  eq : U++S = (List.replicate n a).flatten
  large : 10*a.length ≤ U.length
  room : U.length+31*a.length ≤ n*a.length+2

/-- No length estimate on the corresponding occurrence is assumed. -/
def Corresponds (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (L R S X G Y : Wd m) : Prop :=
  ((setData T D).toTower.ctxS (k+1) 10).MaxOcc X G Y ∧
    ∃ L' d₁ d₂ d₃ V e₁ e₂ e₃ R' P Q : Wd m,
      ((setData T D).toTower.ctxS (k+1) 10).Type2 L R (FreeGroup.invRev S) L' d₁ d₂ d₃ V e₁ e₂ e₃ R' ∧
      L'++d₃ = X++P ∧ e₃++R' = Q++Y ∧ G = P++V++Q

theorem Ready.ctxCan (h : Ready T D L U R a S) : L++U++R ∈ ((setData T D).toTower.ctxS (k+1) 10).Can := by
  change L++U++R ∈ (setData T D).Can k
  rw [setData_Can_of_le T D le_rfl]; exact h.can

theorem Ready.pos (h : Ready T D L U R a S) : 1 ≤ n := by
  have hl := h.root.prim.length_pos
  have := h.room
  by_contra! bad
  rw [show n = 0 by omega,zero_mul] at this; omega

theorem Ready.exists_corresponding (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) :
    ∃ X G Y, Corresponds T D L R S X G Y := by
  have ax := selected_axioms h.pos sel
  have ha := (at_root sel h.pos).mpr h.root
  have hc : ((setData T D).toTower.ctxS (k+1) 10).IsCompl a U (FreeGroup.invRev S) := ⟨S,h.eq,(TowerGlue.winv_linv _).symm⟩
  obtain ⟨L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',cut⟩ :=
    ax.lemma_4_25 a ha L U R _ h.ctxCan h.maximal hc
      (show 10*a.length ≤ U.length by have := h.large; omega)
      (show U.length+2*(10*a.length) ≤ n*a.length by have := h.root.prim.length_pos; have := h.room; omega)
  have sub : V <:+: FreeGroup.invRev S := ⟨d₂,e₁,cut.hv.symm⟩
  have fv : FracPower (FreeGroup.invRev a) V :=
    ⟨n,sub.trans (show FreeGroup.invRev S <+: (List.replicate n (FreeGroup.invRev a)).flatten
      from ⟨FreeGroup.invRev U,by rw [← S41.invRev_pow,← h.eq,FreeGroup.invRev_append]⟩).isInfix⟩
  obtain ⟨X,P,Q,Y,hp,hq,hm⟩ := extend_occ ((setData T D).toTower.ctxS (k+1) 10) (L'++d₃) V (e₃++R')
    ⟨_,(at_root sel h.pos).mpr (h.root.inverse le_rfl),fv⟩
  exact ⟨X,_,Y,hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,cut,hp,hq,rfl⟩

theorem Corresponds.result (h : Corresponds T D L R S X G Y) :
    T.can k (L++FreeGroup.invRev S++R) = X++G++Y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cut,hp,hq,rfl⟩ := h
  have e := cut.hres
  change (setData T D).can k _ = _ at e
  rw [setData_can_of_le T D le_rfl,hp] at e
  simp only [List.append_assoc] at e ⊢
  rw [hq] at e; simpa only [List.append_assoc] using e

theorem Ready.margins (h : Ready T D L U R a S) (sel : D.Rel = Selection.nextRel T k)
    {L' d₁ d₂ d₃ e₁ e₂ e₃ R' : Wd m}
    (cut : ((setData T D).toTower.ctxS (k+1) 10).Type2 L R (FreeGroup.invRev S) L' d₁ d₂ d₃ V e₁ e₂ e₃ R')
    (hp : L'++d₃ = X++P) (hq : e₃++R' = Q++Y)
    (hm : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc X (P++V++Q) Y) :
    d₂.length < 10*a.length ∧ e₁.length < 10*a.length ∧
    P.length < 10*a.length ∧ Q.length < 10*a.length ∧ 11*a.length ≤ V.length ∧
    FracPower (FreeGroup.invRev a) (P++V++Q) := by
  have ax := selected_axioms h.pos sel
  have ha := (at_root sel h.pos).mpr h.root
  have hc : ((setData T D).toTower.ctxS (k+1) 10).IsCompl a U (FreeGroup.invRev S) := ⟨S,h.eq,(TowerGlue.winv_linv _).symm⟩
  obtain ⟨hd,he,eq⟩ := ax.cost_sides ha hc cut
  change d₂.length < 10*a.length at hd
  change e₁.length < 10*a.length at he
  rw [FreeGroup.invRev_length] at eq
  have size := congrArg List.length h.eq
  rw [List.length_append,length_flatten_replicate] at size
  have len : 11*a.length ≤ V.length := by have := h.room; omega
  have base : d₂++V++(e₁++FreeGroup.invRev U) =
      (List.replicate n (FreeGroup.invRev a)).flatten := by
    rw [← S41.invRev_pow,← h.eq,FreeGroup.invRev_append,cut.hv,List.append_assoc _ e₁]
  obtain ⟨b,hb,fr⟩ := hm.1
  obtain ⟨N,pref,suff,fg,_⟩ := align h.pos (h.root.inverse le_rfl)
    ((at_root sel h.pos).mp hb) base (by rw [FreeGroup.invRev_length];omega) fr
  have l : 10*a.length ≤ U.length := by have := h.large;omega
  have u : U.length < n*a.length := by have := h.room;have := h.root.prim.length_pos;omega
  rw [← TowerGlue.winv_linv a] at pref suff
  rw [← TowerGlue.winv_linv U] at suff
  exact ⟨hd,he,ax.cost_left ha h.ctxCan h.maximal hc l u cut ⟨X,hp.symm⟩ pref,
    ax.cost_right ha h.ctxCan h.maximal hc l u cut ⟨Y,hq.symm⟩ suff,len,fg⟩

theorem Ready.cost (h : Ready T D L U R a S) (sel : D.Rel = Selection.nextRel T k)
    (g : Corresponds T D L R S X G Y) :
    n*a.length+2 ≤ U.length+G.length+20*a.length ∧
    U.length+G.length+2 ≤ n*a.length+20*a.length ∧
    11*a.length ≤ G.length ∧ FracPower (FreeGroup.invRev a) G := by
  obtain ⟨hm,_,_,_,_,_,_,_,_,_,_,_,cut,hp,hq,rfl⟩ := g
  obtain ⟨hd,he,lp,lq,len,fg⟩ := h.margins sel cut hp hq hm
  have size := congrArg List.length h.eq
  have e := congrArg List.length cut.hv
  simp only [List.length_append,length_flatten_replicate,FreeGroup.invRev_length] at size e ⊢
  exact ⟨by omega,by omega,by omega,fg⟩

end Burnside253.Paths
end
