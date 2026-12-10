/-
  FORM-20742: Complete Resolution of Open Problems 1 and 2 from
  A. Kashuri and R. Liko, "Some new results of two open problems related to
  integral inequalities", J. Math. Inequal. 10(3) (2016), 877-883.

  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

namespace Form20742

/-! ## Section 1: Exact Rationals (`Q`) -/

structure RawQ where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace RawQ

theorem den_int_pos (a : RawQ) : (0 : Int) < (a.den : Int) :=
  Int.natCast_pos.mpr a.den_pos

theorem den_int_nonneg (a : RawQ) : (0 : Int) ≤ (a.den : Int) :=
  Int.natCast_nonneg a.den

theorem den_int_ne_zero (a : RawQ) : (a.den : Int) ≠ 0 :=
  Int.ne_of_gt a.den_int_pos

def equiv (a b : RawQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem equiv_refl (a : RawQ) : equiv a a := rfl

theorem equiv_symm {a b : RawQ} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : RawQ} (h1 : equiv a b) (h2 : equiv b c) : equiv a c := by
  unfold equiv at *
  have h : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    grind
  exact Int.eq_of_mul_eq_mul_right b.den_int_ne_zero h

instance instSetoid : Setoid RawQ where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def zero : RawQ := ⟨0, 1, by omega⟩
def one : RawQ := ⟨1, 1, by omega⟩
def ofInt (n : Int) : RawQ := ⟨n, 1, by omega⟩
def ofNat (n : Nat) : RawQ := ⟨(n : Int), 1, by omega⟩

def neg (a : RawQ) : RawQ := ⟨-a.num, a.den, a.den_pos⟩

def add (a b : RawQ) : RawQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : RawQ) : RawQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : RawQ) : RawQ :=
  if h : a.num > 0 then
    ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else if h2 : a.num < 0 then
    ⟨-(a.den : Int), a.num.natAbs, by omega⟩
  else
    zero

def le (a b : RawQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def abs (a : RawQ) : RawQ :=
  ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

end RawQ

def Q : Type := Quotient RawQ.instSetoid

namespace Q

def mk (n : Int) (d : Nat) (hd : 0 < d) : Q := Quotient.mk _ ⟨n, d, hd⟩
def zero : Q := Quotient.mk _ RawQ.zero
def one : Q := Quotient.mk _ RawQ.one
def ofInt (n : Int) : Q := Quotient.mk _ (RawQ.ofInt n)
def ofNat (n : Nat) : Q := Quotient.mk _ (RawQ.ofNat n)

instance : Zero Q := ⟨zero⟩
instance : One Q := ⟨one⟩
instance : OfNat Q n := ⟨ofNat n⟩

theorem neg_resp {a b : RawQ} (h : RawQ.equiv a b) : RawQ.equiv (RawQ.neg a) (RawQ.neg b) := by
  unfold RawQ.equiv RawQ.neg at *; grind

def neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk _ (RawQ.neg a)) (fun _ _ h => Quotient.sound (neg_resp h))

instance : Neg Q := ⟨neg⟩

theorem add_resp {a1 a2 b1 b2 : RawQ} (h1 : RawQ.equiv a1 a2) (h2 : RawQ.equiv b1 b2) :
    RawQ.equiv (RawQ.add a1 b1) (RawQ.add a2 b2) := by
  unfold RawQ.equiv RawQ.add at *
  simp only [Int.natCast_mul]
  grind

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk _ (RawQ.add a b))
    (fun _ _ _ _ h1 h2 => Quotient.sound (add_resp h1 h2))

instance : Add Q := ⟨add⟩

def sub (a b : Q) : Q := a + (-b)
instance : Sub Q := ⟨sub⟩

theorem mul_resp {a1 a2 b1 b2 : RawQ} (h1 : RawQ.equiv a1 a2) (h2 : RawQ.equiv b1 b2) :
    RawQ.equiv (RawQ.mul a1 b1) (RawQ.mul a2 b2) := by
  unfold RawQ.equiv RawQ.mul at *
  simp only [Int.natCast_mul]
  grind

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk _ (RawQ.mul a b))
    (fun _ _ _ _ h1 h2 => Quotient.sound (mul_resp h1 h2))

instance : Mul Q := ⟨mul⟩

theorem inv_resp {a b : RawQ} (h : RawQ.equiv a b) : RawQ.equiv (RawQ.inv a) (RawQ.inv b) := by
  unfold RawQ.equiv RawQ.inv at *
  have ha_d := a.den_int_pos
  have hb_d := b.den_int_pos
  by_cases ha1 : a.num > 0
  · have hb1 : b.num > 0 := by
      have hp : a.num * (b.den : Int) > 0 := Int.mul_pos ha1 hb_d
      rw [h] at hp
      exact Classical.byContradiction fun hnb => by
        have hle : b.num * (a.den : Int) ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg (by omega) a.den_int_nonneg
        omega
    simp only [ha1, hb1, ↓reduceDIte]
    have ha_abs : (a.num.natAbs : Int) = a.num := by omega
    have hb_abs : (b.num.natAbs : Int) = b.num := by omega
    rw [ha_abs, hb_abs]; grind
  · by_cases ha2 : a.num < 0
    · have hb1 : ¬(b.num > 0) := fun hpos => by
        have h1 : a.num * (b.den : Int) < 0 := Int.mul_neg_of_neg_of_pos ha2 hb_d
        have h2 : b.num * (a.den : Int) > 0 := Int.mul_pos hpos ha_d
        omega
      have hb2 : b.num < 0 := by
        have hn : a.num * (b.den : Int) < 0 := Int.mul_neg_of_neg_of_pos ha2 hb_d
        rw [h] at hn
        exact Classical.byContradiction fun hnb => by
          have hge : b.num * (a.den : Int) ≥ 0 :=
            Int.mul_nonneg (by omega) a.den_int_nonneg
          omega
      simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]
      have ha_abs : (a.num.natAbs : Int) = -a.num := by omega
      have hb_abs : (b.num.natAbs : Int) = -b.num := by omega
      rw [ha_abs, hb_abs]; grind
    · have ha0 : a.num = 0 := by omega
      have hb0 : b.num = 0 := by
        rw [ha0, Int.zero_mul] at h
        rcases Int.mul_eq_zero.mp h.symm with hbn | hda
        · exact hbn
        · exact absurd hda a.den_int_ne_zero
      have hb1 : ¬(b.num > 0) := by omega
      have hb2 : ¬(b.num < 0) := by omega
      simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]

def inv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk _ (RawQ.inv a)) (fun _ _ h => Quotient.sound (inv_resp h))

def div (a b : Q) : Q := a * inv b
instance : Div Q := ⟨div⟩

theorem le_resp {a1 a2 b1 b2 : RawQ} (h1 : RawQ.equiv a1 a2) (h2 : RawQ.equiv b1 b2) :
    RawQ.le a1 b1 = RawQ.le a2 b2 := by
  apply propext
  unfold RawQ.equiv RawQ.le at *
  have hp1 : (0 : Int) < ↑a2.den * ↑b2.den := Int.mul_pos a2.den_int_pos b2.den_int_pos
  have hp2 : (0 : Int) < ↑a1.den * ↑b1.den := Int.mul_pos a1.den_int_pos b1.den_int_pos
  constructor
  · intro hle
    have hmul : a1.num * ↑b1.den * (↑a2.den * ↑b2.den) ≤ b1.num * ↑a1.den * (↑a2.den * ↑b2.den) :=
      Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hp1)
    have hl : a1.num * ↑b1.den * (↑a2.den * ↑b2.den) = a2.num * ↑b2.den * (↑a1.den * ↑b1.den) := by grind
    have hr : b1.num * ↑a1.den * (↑a2.den * ↑b2.den) = b2.num * ↑a2.den * (↑a1.den * ↑b1.den) := by grind
    rw [hl, hr] at hmul
    exact Int.le_of_mul_le_mul_right hmul hp2
  · intro hle
    have hmul : a2.num * ↑b2.den * (↑a1.den * ↑b1.den) ≤ b2.num * ↑a2.den * (↑a1.den * ↑b1.den) :=
      Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hp2)
    have hl : a2.num * ↑b2.den * (↑a1.den * ↑b1.den) = a1.num * ↑b1.den * (↑a2.den * ↑b2.den) := by grind
    have hr : b2.num * ↑a2.den * (↑a1.den * ↑b1.den) = b1.num * ↑a1.den * (↑a2.den * ↑b2.den) := by grind
    rw [hl, hr] at hmul
    exact Int.le_of_mul_le_mul_right hmul hp1

def le : Q → Q → Prop := Quotient.lift₂ RawQ.le (fun _ _ _ _ h1 h2 => le_resp h1 h2)
instance : LE Q := ⟨le⟩

def lt (a b : Q) : Prop := a ≤ b ∧ a ≠ b
instance : LT Q := ⟨lt⟩

theorem abs_resp {a b : RawQ} (h : RawQ.equiv a b) : RawQ.equiv (RawQ.abs a) (RawQ.abs b) := by
  unfold RawQ.equiv RawQ.abs at *
  dsimp only
  have h1 : (a.num * ↑b.den).natAbs = (b.num * ↑a.den).natAbs := congrArg Int.natAbs h
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
  have h2 : (↑(a.num.natAbs * b.den) : Int) = ↑(b.num.natAbs * a.den) := congrArg Nat.cast h1
  simpa only [Int.natCast_mul] using h2

def abs : Q → Q :=
  Quotient.lift (fun a => Quotient.mk _ (RawQ.abs a)) (fun _ _ h => Quotient.sound (abs_resp h))

-- Ring & ordered field lemmas for Q
theorem add_comm (a b : Q) : a + b = b + a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv RawQ.add
  simp only [Int.natCast_mul]; grind

theorem add_assoc (a b c : Q) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv RawQ.add
  simp only [Int.natCast_mul]; grind

theorem zero_add (a : Q) : (0 : Q) + a = a := by
  induction a using Quotient.ind
  apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv RawQ.add RawQ.ofNat
  simp

theorem add_zero (a : Q) : a + (0 : Q) = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : Q) : a + (-a) = 0 := by
  induction a using Quotient.ind
  apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv RawQ.add RawQ.neg RawQ.ofNat
  simp only [Int.natCast_mul]; grind

theorem neg_add_cancel (a : Q) : (-a) + a = 0 := by rw [add_comm, add_neg_cancel]

theorem mul_comm (a b : Q) : a * b = b * a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv RawQ.mul
  simp only [Int.natCast_mul]; grind

theorem mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv RawQ.mul
  simp only [Int.natCast_mul]; grind

theorem one_mul (a : Q) : (1 : Q) * a = a := by
  induction a using Quotient.ind
  apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv RawQ.mul RawQ.ofNat
  simp

theorem mul_one (a : Q) : a * (1 : Q) = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : Q) : (0 : Q) * a = 0 := by
  induction a using Quotient.ind
  apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv RawQ.mul RawQ.ofNat
  simp

theorem mul_zero (a : Q) : a * (0 : Q) = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv RawQ.mul RawQ.add
  simp only [Int.natCast_mul]; grind

theorem right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * inv a = 1 := by
  induction a using Quotient.ind
  rename_i a
  have hnum : a.num ≠ 0 := by
    intro h0; apply ha; apply Quotient.sound
    change RawQ.equiv _ _; unfold RawQ.equiv RawQ.ofNat; rw [h0]; simp
  apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv RawQ.mul RawQ.inv RawQ.ofNat
  by_cases hp : a.num > 0
  · simp only [hp, ↓reduceDIte, Int.natCast_mul]
    have : (a.num.natAbs : Int) = a.num := by omega
    rw [this]; grind
  · have hn : a.num < 0 := by omega
    simp only [hp, hn, ↓reduceDIte, Int.natCast_mul]
    have : (a.num.natAbs : Int) = -a.num := by omega
    rw [this]; grind

theorem le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind; exact Int.le_refl _

theorem le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  rename_i a b c
  change RawQ.le a b at h1; change RawQ.le b c at h2; change RawQ.le a c
  unfold RawQ.le at *
  have t1 : a.num * ↑b.den * ↑c.den ≤ b.num * ↑a.den * ↑c.den :=
    Int.mul_le_mul_of_nonneg_right h1 c.den_int_nonneg
  have t2 : b.num * ↑c.den * ↑a.den ≤ c.num * ↑b.den * ↑a.den :=
    Int.mul_le_mul_of_nonneg_right h2 a.den_int_nonneg
  have t3 : a.num * ↑c.den * ↑b.den ≤ c.num * ↑a.den * ↑b.den := by grind
  exact Int.le_of_mul_le_mul_right t3 b.den_int_pos

theorem le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply Quotient.sound; change RawQ.equiv _ _
  change RawQ.le _ _ at h1; change RawQ.le _ _ at h2
  unfold RawQ.equiv RawQ.le at *; omega

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  change RawQ.le _ _ ∨ RawQ.le _ _; unfold RawQ.le; omega

theorem lt_iff_not_le {a b : Q} : a < b ↔ ¬(b ≤ a) := by
  constructor
  · intro ⟨hle, hne⟩ hba; exact hne (le_antisymm hle hba)
  · intro hnot
    rcases le_total a b with hab | hba
    · exact ⟨hab, fun heq => hnot (heq ▸ le_refl b)⟩
    · exact absurd hba hnot

theorem add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  rename_i a b c
  change RawQ.le a b at h; change RawQ.le (RawQ.add a c) (RawQ.add b c)
  unfold RawQ.le RawQ.add at *
  simp only [Int.natCast_mul]
  have hc : (0 : Int) ≤ ↑c.den * ↑c.den := Int.mul_nonneg c.den_int_nonneg c.den_int_nonneg
  have h1 : a.num * ↑b.den * (↑c.den * ↑c.den) ≤ b.num * ↑a.den * (↑c.den * ↑c.den) :=
    Int.mul_le_mul_of_nonneg_right h hc
  grind

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind; induction b using Quotient.ind
  rename_i a b
  change RawQ.le (RawQ.ofNat 0) a at ha; change RawQ.le (RawQ.ofNat 0) b at hb
  change RawQ.le (RawQ.ofNat 0) (RawQ.mul a b)
  unfold RawQ.le RawQ.ofNat RawQ.mul at *
  dsimp only at *
  have ha' : 0 ≤ a.num := by omega
  have hb' : 0 ≤ b.num := by omega
  have hab : 0 ≤ a.num * b.num := Int.mul_nonneg ha' hb'
  omega

-- Derived ordered field lemmas for Q
theorem sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl
theorem sub_self (a : Q) : a - a = 0 := add_neg_cancel a
theorem neg_zero : -(0 : Q) = 0 := by
  have h := add_neg_cancel (0 : Q); rw [zero_add] at h; exact h
theorem neg_neg (a : Q) : -(-a) = a := by
  have h1 : (-(-a)) + (-a) = 0 := neg_add_cancel (-a)
  have h2 : a + (-a) = 0 := add_neg_cancel a
  calc -(-a) = -(-a) + 0 := (add_zero _).symm
    _ = -(-a) + ((-a) + a) := by rw [neg_add_cancel]
    _ = ((-(-a)) + (-a)) + a := (add_assoc _ _ _).symm
    _ = 0 + a := by rw [h1]
    _ = a := zero_add a

theorem neg_add (a b : Q) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + ((-a) + (-b)) = 0 := by
    calc (a + b) + ((-a) + (-b))
        = (a + (-a)) + (b + (-b)) := by
            rw [add_assoc, ← add_assoc b, add_comm b (-a), add_assoc (-a), ← add_assoc]
      _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
      _ = 0 := add_zero 0
  calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + ((-a) + (-b))) := by rw [h]
    _ = (-(a + b) + (a + b)) + ((-a) + (-b)) := (add_assoc _ _ _).symm
    _ = 0 + ((-a) + (-b)) := by rw [neg_add_cancel]
    _ = (-a) + (-b) := zero_add _

theorem neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by rw [← right_distrib, add_neg_cancel, zero_mul]
  calc (-a) * b = 0 + (-a) * b := (zero_add _).symm
    _ = (-(a * b) + a * b) + (-a) * b := by rw [neg_add_cancel]
    _ = -(a * b) + (a * b + (-a) * b) := add_assoc _ _ _
    _ = -(a * b) + 0 := by rw [h]
    _ = -(a * b) := add_zero _

theorem mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_sub (a b : Q) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

theorem add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b := by
  rw [add_comm c a, add_comm c b]; exact add_le_add_right h c

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right h (-a + -b)
  have hl : a + (-a + -b) = -b := by rw [← add_assoc, add_neg_cancel, zero_add]
  have hr : b + (-a + -b) = -a := by rw [add_comm (-a) (-b), ← add_assoc, add_neg_cancel, zero_add]
  rw [hl, hr] at h1; exact h1

theorem sub_nonneg {a b : Q} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := add_le_add_right h b
    rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-b)
    rw [add_neg_cancel] at h1
    exact h1

theorem lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨le_trans h1 h2.1, fun heq => h2.2 (le_antisymm h2.1 (heq ▸ h1))⟩

theorem lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨le_trans h1.1 h2, fun heq => h1.2 (le_antisymm h1.1 (heq ▸ h2))⟩

theorem lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_le_of_lt h1.1 h2

theorem lt_irrefl (a : Q) : ¬(a < a) := fun h => h.2 rfl

theorem add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  refine ⟨add_le_add_right h.1 c, fun heq => h.2 ?_⟩
  calc a = (a + c) + (-c) := by rw [add_assoc, add_neg_cancel, add_zero]
    _ = (b + c) + (-c) := by rw [heq]
    _ = b := by rw [add_assoc, add_neg_cancel, add_zero]

theorem add_lt_add_left {a b : Q} (h : a < b) (c : Q) : c + a < c + b := by
  rw [add_comm c a, add_comm c b]; exact add_lt_add_right h c

theorem add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ b - a := sub_nonneg.mpr h
  have h2 : 0 ≤ c * (b - a) := mul_nonneg hc h1
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg] at h2
  exact sub_nonneg.mp h2

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg ha.1 hb.1, fun h0 => ?_⟩
  have ha0 : a ≠ 0 := fun h => ha.2 h.symm
  have h1 : b = 0 := by
    calc b = 1 * b := (one_mul b).symm
      _ = (inv a * a) * b := by rw [mul_comm (inv a) a, mul_inv_cancel ha0]
      _ = inv a * (a * b) := mul_assoc _ _ _
      _ = inv a * 0 := by rw [h0.symm]
      _ = 0 := mul_zero _
  exact hb.2 h1.symm

theorem mul_lt_mul_of_pos_left {a b c : Q} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have h1 : 0 < b - a := by
    have := add_lt_add_right h (-a); rwa [add_neg_cancel] at this
  have h2 : 0 < c * (b - a) := mul_pos hc h1
  rw [sub_eq_add_neg, left_distrib, mul_neg] at h2
  have h3 := add_lt_add_right h2 (c * a)
  rw [zero_add, add_assoc, neg_add_cancel, add_zero] at h3
  exact h3

theorem mul_lt_mul_of_pos_right {a b c : Q} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem zero_lt_one : (0 : Q) < 1 := by
  constructor
  · change RawQ.le (RawQ.ofNat 0) (RawQ.ofNat 1); unfold RawQ.le RawQ.ofNat; dsimp; omega
  · intro h
    have hq := Quotient.exact h
    change RawQ.equiv (RawQ.ofNat 0) (RawQ.ofNat 1) at hq
    unfold RawQ.equiv RawQ.ofNat at hq; dsimp at hq; omega

theorem inv_pos {a : Q} (ha : 0 < a) : 0 < inv a := by
  rcases le_total (inv a) 0 with hle | hge
  · exfalso
    have h1 : a * inv a ≤ a * 0 := mul_le_mul_of_nonneg_left hle ha.1
    rw [mul_inv_cancel (fun h => ha.2 h.symm), mul_zero] at h1
    exact lt_iff_not_le.mp zero_lt_one h1
  · refine ⟨hge, fun h0 => ?_⟩
    have h1 := mul_inv_cancel (fun h => ha.2 h.symm)
    rw [← h0, mul_zero] at h1
    exact zero_lt_one.2 h1

theorem abs_eq_self {a : Q} (ha : 0 ≤ a) : abs a = a := by
  induction a using Quotient.ind; rename_i a
  change RawQ.le (RawQ.ofNat 0) a at ha
  unfold RawQ.le RawQ.ofNat at ha; dsimp at ha
  apply Quotient.sound; change RawQ.equiv (RawQ.abs a) a
  unfold RawQ.equiv RawQ.abs; dsimp
  have : (a.num.natAbs : Int) = a.num := by omega
  rw [this]

theorem abs_eq_neg {a : Q} (ha : a ≤ 0) : abs a = -a := by
  induction a using Quotient.ind; rename_i a
  change RawQ.le a (RawQ.ofNat 0) at ha
  unfold RawQ.le RawQ.ofNat at ha; dsimp at ha
  apply Quotient.sound; change RawQ.equiv (RawQ.abs a) (RawQ.neg a)
  unfold RawQ.equiv RawQ.abs RawQ.neg; dsimp
  have : (a.num.natAbs : Int) = -a.num := by omega
  rw [this]

theorem abs_nonneg (a : Q) : 0 ≤ abs a := by
  rcases le_total 0 a with h | h
  · rw [abs_eq_self h]; exact h
  · rw [abs_eq_neg h]; have := neg_le_neg h; rwa [neg_zero] at this

theorem le_abs_self (a : Q) : a ≤ abs a := by
  rcases le_total 0 a with h | h
  · rw [abs_eq_self h]; exact le_refl a
  · rw [abs_eq_neg h]; exact le_trans h (by have := neg_le_neg h; rwa [neg_zero] at this)

theorem neg_le_abs_self (a : Q) : -a ≤ abs a := by
  rcases le_total 0 a with h | h
  · rw [abs_eq_self h]; exact le_trans (by have := neg_le_neg h; rwa [neg_zero] at this) h
  · rw [abs_eq_neg h]; exact le_refl (-a)

theorem abs_le {a b : Q} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self a) h⟩
    have h1 := neg_le_neg (le_trans (neg_le_abs_self a) h)
    rwa [neg_neg] at h1
  · intro ⟨h1, h2⟩
    rcases le_total 0 a with ha | ha
    · rwa [abs_eq_self ha]
    · rw [abs_eq_neg ha]; have := neg_le_neg h1; rwa [neg_neg] at this

theorem abs_lt {a b : Q} : abs a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    refine ⟨?_, lt_of_le_of_lt (le_abs_self a) h⟩
    have h1 : -a < b := lt_of_le_of_lt (neg_le_abs_self a) h
    have h2 : -b ≤ a := (abs_le.mp h.1).1
    refine ⟨h2, fun heq => h1.2 ?_⟩
    rw [← heq, neg_neg]
  · intro ⟨h1, h2⟩
    rcases le_total 0 a with ha | ha
    · rwa [abs_eq_self ha]
    · rw [abs_eq_neg ha]
      refine ⟨by have := neg_le_neg h1.1; rwa [neg_neg] at this, fun heq => h1.2 ?_⟩
      rw [← heq, neg_neg]

theorem abs_neg (a : Q) : abs (-a) = abs a := by
  rcases le_total 0 a with h | h
  · have h' : -a ≤ 0 := by have := neg_le_neg h; rwa [neg_zero] at this
    rw [abs_eq_neg h', neg_neg, abs_eq_self h]
  · have h' : 0 ≤ -a := by have := neg_le_neg h; rwa [neg_zero] at this
    rw [abs_eq_self h', abs_eq_neg h]

theorem abs_add_le (a b : Q) : abs (a + b) ≤ abs a + abs b := by
  apply abs_le.mpr
  constructor
  · rw [neg_add]
    have h1 : -abs a ≤ a := (abs_le.mp (le_refl (abs a))).1
    have h2 : -abs b ≤ b := (abs_le.mp (le_refl (abs b))).1
    exact add_le_add h1 h2
  · exact add_le_add (le_abs_self a) (le_abs_self b)

theorem abs_mul (a b : Q) : abs (a * b) = abs a * abs b := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_eq_self ha, abs_eq_self hb, abs_eq_self (mul_nonneg ha hb)]
  · have hb' : 0 ≤ -b := by have := neg_le_neg hb; rwa [neg_zero] at this
    have hab : a * b ≤ 0 := by
      have := mul_nonneg ha hb'; rw [mul_neg] at this
      have := neg_le_neg this; rwa [neg_neg, neg_zero] at this
    rw [abs_eq_self ha, abs_eq_neg hb, abs_eq_neg hab, mul_neg]
  · have ha' : 0 ≤ -a := by have := neg_le_neg ha; rwa [neg_zero] at this
    have hab : a * b ≤ 0 := by
      have := mul_nonneg ha' hb; rw [neg_mul] at this
      have := neg_le_neg this; rwa [neg_neg, neg_zero] at this
    rw [abs_eq_neg ha, abs_eq_self hb, abs_eq_neg hab, neg_mul]
  · have ha' : 0 ≤ -a := by have := neg_le_neg ha; rwa [neg_zero] at this
    have hb' : 0 ≤ -b := by have := neg_le_neg hb; rwa [neg_zero] at this
    have hab : 0 ≤ a * b := by
      have := mul_nonneg ha' hb'; rwa [neg_mul, mul_neg, neg_neg] at this
    rw [abs_eq_neg ha, abs_eq_neg hb, abs_eq_self hab, neg_mul, mul_neg, neg_neg]

theorem abs_sub_comm (a b : Q) : abs (a - b) = abs (b - a) := by
  rw [← neg_sub a b, abs_neg]

theorem abs_sub_le (a b c : Q) : abs (a - c) ≤ abs (a - b) + abs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-b), neg_add_cancel, zero_add]
  rw [h]; exact abs_add_le _ _

theorem ofNat_add (m n : Nat) : (ofNat (m + n) : Q) = ofNat m + ofNat n := by
  apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv RawQ.add RawQ.ofNat
  dsimp; omega

theorem ofNat_mul (m n : Nat) : (ofNat (m * n) : Q) = ofNat m * ofNat n := by
  apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv RawQ.mul RawQ.ofNat
  simp [Int.natCast_mul]

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : Q) < ofNat n := by
  constructor
  · change RawQ.le (RawQ.ofNat 0) (RawQ.ofNat n); unfold RawQ.le RawQ.ofNat; dsimp; omega
  · intro h; have hq := Quotient.exact h
    change RawQ.equiv (RawQ.ofNat 0) (RawQ.ofNat n) at hq
    unfold RawQ.equiv RawQ.ofNat at hq; dsimp at hq; omega

theorem two_pos : (0 : Q) < 2 := ofNat_pos (Nat.succ_pos 1)

theorem half_pos {a : Q} (ha : 0 < a) : 0 < a / 2 :=
  mul_pos ha (inv_pos two_pos)

theorem half_add_half (a : Q) : a / 2 + a / 2 = a := by
  change a * inv 2 + a * inv 2 = a
  rw [← left_distrib]
  have h2 : inv (2 : Q) + inv (2 : Q) = 1 := by
    have h1 : (1 : Q) + 1 = 2 := by
      change ofNat 1 + ofNat 1 = ofNat 2; rw [← ofNat_add]
    calc inv 2 + inv 2 = 1 * inv 2 + 1 * inv 2 := by rw [one_mul]
      _ = (1 + 1) * inv 2 := (right_distrib _ _ _).symm
      _ = 2 * inv 2 := by rw [h1]
      _ = 1 := mul_inv_cancel (fun h => two_pos.2 h.symm)
  rw [h2, mul_one]

theorem exists_nat_gt (a : Q) : ∃ n : Nat, a < ofNat n := by
  induction a using Quotient.ind; rename_i a
  refine ⟨a.num.natAbs + 1, ?_⟩
  have hd : (1 : Int) ≤ (↑a.den : Int) := by have := a.den_int_pos; omega
  have hpos : (0 : Int) < ↑(a.num.natAbs + 1) := Int.natCast_pos.mpr (Nat.succ_pos _)
  have hmul : ↑(a.num.natAbs + 1) * 1 ≤ ↑(a.num.natAbs + 1) * (↑a.den : Int) :=
    Int.mul_le_mul_of_nonneg_left hd (Int.le_of_lt hpos)
  have hlt : a.num < ↑(a.num.natAbs + 1) * (↑a.den : Int) := by
    have : a.num < ↑(a.num.natAbs + 1) := by omega
    omega
  constructor
  · change RawQ.le a (RawQ.ofNat (a.num.natAbs + 1))
    unfold RawQ.le RawQ.ofNat; dsimp; simp only [Int.natCast_add, Int.natCast_one] at hlt; omega
  · intro h
    have hq := Quotient.exact h
    change RawQ.equiv a (RawQ.ofNat (a.num.natAbs + 1)) at hq
    unfold RawQ.equiv RawQ.ofNat at hq; dsimp at hq
    simp only [Int.natCast_add, Int.natCast_one] at hlt; omega

theorem exists_inv_nat_lt {ε : Q} (hε : 0 < ε) : ∃ n : Nat, 0 < n ∧ inv (ofNat n) < ε := by
  rcases exists_nat_gt (inv ε) with ⟨n, hn⟩
  have hn_pos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exfalso
      have := lt_trans (inv_pos hε) hn
      exact lt_irrefl 0 this
    · exact hpos
  refine ⟨n, hn_pos, ?_⟩
  have h1 := mul_lt_mul_of_pos_left hn (mul_pos hε (inv_pos (ofNat_pos hn_pos)))
  have hl : ε * inv (ofNat n) * inv ε = inv (ofNat n) := by
    rw [mul_assoc, mul_comm (inv (ofNat n)), ← mul_assoc, mul_inv_cancel (fun h => hε.2 h.symm), one_mul]
  have hr : ε * inv (ofNat n) * ofNat n = ε := by
    rw [mul_assoc, mul_comm (inv (ofNat n)), mul_inv_cancel (fun h => (ofNat_pos hn_pos).2 h.symm), mul_one]
  rw [hl, hr] at h1
  exact h1

def pow (a : Q) : Nat → Q
  | 0 => 1
  | n + 1 => pow a n * a

theorem pow_nonneg {a : Q} (ha : 0 ≤ a) : ∀ n, 0 ≤ pow a n
  | 0 => zero_lt_one.1
  | n + 1 => mul_nonneg (pow_nonneg ha n) ha

theorem pow_pos {a : Q} (ha : 0 < a) : ∀ n, 0 < pow a n
  | 0 => zero_lt_one
  | n + 1 => mul_pos (pow_pos ha n) ha

theorem le_of_not_lt {a b : Q} (h : ¬(b < a)) : a ≤ b :=
  Classical.byContradiction fun hna => h (lt_iff_not_le.mpr hna)

noncomputable def qmax (a b : Q) : Q :=
  @ite Q (a ≤ b) (Classical.propDecidable _) b a

theorem le_qmax_left (a b : Q) : a ≤ qmax a b := by
  unfold qmax; split
  · assumption
  · exact le_refl a

theorem le_qmax_right (a b : Q) : b ≤ qmax a b := by
  unfold qmax; split
  · exact le_refl b
  · rename_i h; exact (lt_iff_not_le.mpr h).1

theorem qmax_pos_of_pos_left {a b : Q} (ha : 0 < a) : 0 < qmax a b :=
  lt_of_lt_of_le ha (le_qmax_left a b)

theorem abs_sub_abs_le (x y : Q) : abs (abs x - abs y) ≤ abs (x - y) := by
  apply abs_le.mpr
  constructor
  · have h1 : abs y ≤ abs (y - x) + abs x := by
      have heq : y = (y - x) + x := by
        rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
      conv => lhs; rw [heq]
      exact abs_add_le _ _
    rw [abs_sub_comm] at h1
    have h2 := add_le_add_right h1 (-abs y + -abs (x - y))
    have hl : abs y + (-abs y + -abs (x - y)) = -abs (x - y) := by
      rw [← add_assoc, add_neg_cancel, zero_add]
    have hr : abs (x - y) + abs x + (-abs y + -abs (x - y)) = abs x - abs y := by
      calc abs (x - y) + abs x + (-abs y + -abs (x - y))
          = abs (x - y) + abs x + (-abs (x - y) + -abs y) := by rw [add_comm (-abs y)]
        _ = (abs (x - y) + abs x + -abs (x - y)) + -abs y := (add_assoc _ _ _).symm
        _ = (abs x + abs (x - y) + -abs (x - y)) + -abs y := by rw [add_comm (abs (x - y)) (abs x)]
        _ = (abs x + (abs (x - y) + -abs (x - y))) + -abs y := by rw [add_assoc (abs x)]
        _ = abs x - abs y := by rw [add_neg_cancel, add_zero, ← sub_eq_add_neg]
    rw [hl, hr] at h2; exact h2
  · have h1 : abs x ≤ abs (x - y) + abs y := by
      have heq : x = (x - y) + y := by
        rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
      conv => lhs; rw [heq]
      exact abs_add_le _ _
    have h2 := add_le_add_right h1 (-abs y)
    rwa [add_assoc, add_neg_cancel, add_zero] at h2

theorem lt_of_forall_pos {a b : Q} (h : ∀ ε : Q, 0 < ε → a ≤ b + ε) : a ≤ b := by
  apply Classical.byContradiction
  intro hnot
  have hlt : b < a := lt_iff_not_le.mpr hnot
  have hdiff : 0 < a - b := by
    have := add_lt_add_right hlt (-b); rwa [add_neg_cancel] at this
  have hε := half_pos hdiff
  have hle := h ((a - b) / 2) hε
  have hlt2 : b + (a - b) / 2 < a := by
    have hsum : b + (a - b) = a := by
      rw [sub_eq_add_neg, add_comm a (-b), ← add_assoc, add_neg_cancel, zero_add]
    have h1 : (a - b) / 2 < a - b := by
      have := add_lt_add_left hε ((a - b) / 2)
      rwa [add_zero, half_add_half] at this
    have := add_lt_add_left h1 b
    rwa [hsum] at this
  exact lt_iff_not_le.mp hlt2 hle

end Q

/-! ## Section 2: Cauchy Reals (`R`) -/

structure CauchySeq where
  seq : Nat → Q
  isCauchy : ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (seq m - seq n) < ε

namespace CauchySeq

def equiv (a b : CauchySeq) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (a.seq n - b.seq n) < ε

theorem equiv_refl (a : CauchySeq) : equiv a a := fun ε hε =>
  ⟨0, fun n _ => by rw [Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]; exact hε⟩

theorem equiv_symm {a b : CauchySeq} (h : equiv a b) : equiv b a := fun ε hε => by
  rcases h ε hε with ⟨N, hN⟩
  exact ⟨N, fun n hn => by rw [Q.abs_sub_comm]; exact hN n hn⟩

theorem equiv_trans {a b c : CauchySeq} (h1 : equiv a b) (h2 : equiv b c) : equiv a c :=
  fun ε hε => by
    rcases h1 (ε / 2) (Q.half_pos hε) with ⟨N1, hN1⟩
    rcases h2 (ε / 2) (Q.half_pos hε) with ⟨N2, hN2⟩
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    have hm1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have htri := Q.abs_sub_le (a.seq n) (b.seq n) (c.seq n)
    have hsum := Q.add_lt_add (hN1 n hm1) (hN2 n hm2)
    rw [Q.half_add_half] at hsum
    exact Q.lt_of_le_of_lt htri hsum

instance instSetoid : Setoid CauchySeq where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def const (q : Q) : CauchySeq where
  seq := fun _ => q
  isCauchy := fun ε hε => ⟨0, fun _ _ _ _ => by rw [Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]; exact hε⟩

theorem bounded (a : CauchySeq) : ∃ B : Q, 0 < B ∧ ∀ n : Nat, Q.abs (a.seq n) ≤ B := by
  rcases a.isCauchy 1 Q.zero_lt_one with ⟨N, hN⟩
  -- Bound the finite prefix 0..N
  have hprefix : ∀ K : Nat, ∃ M : Q, 0 < M ∧ ∀ k : Nat, k ≤ K → Q.abs (a.seq k) ≤ M := by
    intro K
    induction K with
    | zero =>
      refine ⟨Q.abs (a.seq 0) + 1, Q.lt_of_le_of_lt (Q.abs_nonneg _) (by
        have := Q.add_lt_add_left Q.zero_lt_one (Q.abs (a.seq 0)); rwa [Q.add_zero] at this), ?_⟩
      intro k hk
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      rw [hk0]
      have := Q.add_le_add_left Q.zero_lt_one.1 (Q.abs (a.seq 0)); rwa [Q.add_zero] at this
    | succ k ih =>
      rcases ih with ⟨M, hMpos, hM⟩
      refine ⟨Q.qmax M (Q.abs (a.seq (k + 1))), Q.qmax_pos_of_pos_left hMpos, fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact Q.le_qmax_right _ _
      · exact Q.le_trans (hM j (Nat.le_of_lt_succ hlt)) (Q.le_qmax_left _ _)
  rcases hprefix N with ⟨M, hMpos, hM⟩
  refine ⟨M + 1, Q.lt_trans hMpos (by
    have := Q.add_lt_add_left Q.zero_lt_one M; rwa [Q.add_zero] at this), fun n => ?_⟩
  rcases Nat.le_total n N with hle | hge
  · exact Q.le_trans (hM n hle) (by
      have := Q.add_le_add_left Q.zero_lt_one.1 M; rwa [Q.add_zero] at this)
  · have hdiff := (hN n N hge (Nat.le_refl N)).1
    have htri : Q.abs (a.seq n) ≤ Q.abs (a.seq n - a.seq N) + Q.abs (a.seq N) := by
      have heq : a.seq n = (a.seq n - a.seq N) + a.seq N := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
      conv => lhs; rw [heq]
      exact Q.abs_add_le _ _
    have h1 := Q.add_le_add hdiff (hM N (Nat.le_refl N))
    rw [Q.add_comm 1 M] at h1
    exact Q.le_trans htri h1

def neg (a : CauchySeq) : CauchySeq where
  seq := fun n => -(a.seq n)
  isCauchy := fun ε hε => by
    rcases a.isCauchy ε hε with ⟨N, hN⟩
    refine ⟨N, fun m n hm hn => ?_⟩
    have heq : -(a.seq m) - -(a.seq n) = -(a.seq m - a.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
    rw [heq, Q.abs_neg]
    exact hN m n hm hn

def add (a b : CauchySeq) : CauchySeq where
  seq := fun n => a.seq n + b.seq n
  isCauchy := fun ε hε => by
    rcases a.isCauchy (ε / 2) (Q.half_pos hε) with ⟨N1, hN1⟩
    rcases b.isCauchy (ε / 2) (Q.half_pos hε) with ⟨N2, hN2⟩
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have hm1 := Nat.le_trans (Nat.le_max_left N1 N2) hm
    have hn1 := Nat.le_trans (Nat.le_max_left N1 N2) hn
    have hm2 := Nat.le_trans (Nat.le_max_right N1 N2) hm
    have hn2 := Nat.le_trans (Nat.le_max_right N1 N2) hn
    have heq : (a.seq m + b.seq m) - (a.seq n + b.seq n) =
        (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
      rw [Q.add_assoc, ← Q.add_assoc (b.seq m), Q.add_comm (b.seq m) (-a.seq n),
          Q.add_assoc (-a.seq n), ← Q.add_assoc]
    rw [heq]
    have htri := Q.abs_add_le (a.seq m - a.seq n) (b.seq m - b.seq n)
    have hsum := Q.add_lt_add (hN1 m n hm1 hn1) (hN2 m n hm2 hn2)
    rw [Q.half_add_half] at hsum
    exact Q.lt_of_le_of_lt htri hsum

def mul (a b : CauchySeq) : CauchySeq where
  seq := fun n => a.seq n * b.seq n
  isCauchy := fun ε hε => by
    rcases a.bounded with ⟨Ba, hBa, hBa_le⟩
    rcases b.bounded with ⟨Bb, hBb, hBb_le⟩
    have hε1 : 0 < (ε / 2) * Q.inv Bb := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBb)
    have hε2 : 0 < (ε / 2) * Q.inv Ba := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBa)
    rcases a.isCauchy _ hε1 with ⟨N1, hN1⟩
    rcases b.isCauchy _ hε2 with ⟨N2, hN2⟩
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have hm1 := Nat.le_trans (Nat.le_max_left N1 N2) hm
    have hn1 := Nat.le_trans (Nat.le_max_left N1 N2) hn
    have hm2 := Nat.le_trans (Nat.le_max_right N1 N2) hm
    have hn2 := Nat.le_trans (Nat.le_max_right N1 N2) hn
    have heq : a.seq m * b.seq m - a.seq n * b.seq n =
        (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
          Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg,
          Q.add_assoc, ← Q.add_assoc (-(a.seq n * b.seq m)), Q.neg_add_cancel, Q.zero_add]
    rw [heq]
    have htri := Q.abs_add_le ((a.seq m - a.seq n) * b.seq m) (a.seq n * (b.seq m - b.seq n))
    rw [Q.abs_mul, Q.abs_mul] at htri
    have t1 : Q.abs (a.seq m - a.seq n) * Q.abs (b.seq m) < ε / 2 := by
      have h1 := Q.mul_le_mul_of_nonneg_left (hBb_le m) (Q.abs_nonneg (a.seq m - a.seq n))
      have h2 := Q.mul_lt_mul_of_pos_right (hN1 m n hm1 hn1) hBb
      rw [Q.mul_assoc, Q.mul_comm (Q.inv Bb) Bb, Q.mul_inv_cancel (fun h => hBb.2 h.symm), Q.mul_one] at h2
      exact Q.lt_of_le_of_lt h1 h2
    have t2 : Q.abs (a.seq n) * Q.abs (b.seq m - b.seq n) < ε / 2 := by
      have h1 := Q.mul_le_mul_of_nonneg_right (hBa_le n) (Q.abs_nonneg (b.seq m - b.seq n))
      have h2 := Q.mul_lt_mul_of_pos_left (hN2 m n hm2 hn2) hBa
      have hr : Ba * (ε / 2 * Q.inv Ba) = ε / 2 := by
        rw [Q.mul_comm (ε / 2), ← Q.mul_assoc, Q.mul_inv_cancel (fun h => hBa.2 h.symm), Q.one_mul]
      rw [hr] at h2
      exact Q.lt_of_le_of_lt h1 h2
    have hsum := Q.add_lt_add t1 t2
    rw [Q.half_add_half] at hsum
    exact Q.lt_of_le_of_lt htri hsum

def abs (a : CauchySeq) : CauchySeq where
  seq := fun n => Q.abs (a.seq n)
  isCauchy := fun ε hε => by
    rcases a.isCauchy ε hε with ⟨N, hN⟩
    refine ⟨N, fun m n hm hn => Q.lt_of_le_of_lt (Q.abs_sub_abs_le _ _) (hN m n hm hn)⟩

def lt (a b : CauchySeq) : Prop :=
  ∃ ε : Q, 0 < ε ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n + ε ≤ b.seq n

end CauchySeq

def R : Type := Quotient CauchySeq.instSetoid

namespace R

def ofQ (q : Q) : R := Quotient.mk _ (CauchySeq.const q)
def zero : R := ofQ 0
def one : R := ofQ 1
def ofNat (n : Nat) : R := ofQ (Q.ofNat n)
def ofInt (n : Int) : R := ofQ (Q.ofInt n)

instance : Zero R := ⟨zero⟩
instance : One R := ⟨one⟩
instance : OfNat R n := ⟨ofNat n⟩

theorem neg_resp {a b : CauchySeq} (h : CauchySeq.equiv a b) :
    CauchySeq.equiv (CauchySeq.neg a) (CauchySeq.neg b) := fun ε hε => by
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  change Q.abs (-a.seq n - -b.seq n) < ε
  have heq : -a.seq n - -b.seq n = -(a.seq n - b.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
  rw [heq, Q.abs_neg]; exact hN n hn

def neg : R → R :=
  Quotient.lift (fun a => Quotient.mk _ (CauchySeq.neg a)) (fun _ _ h => Quotient.sound (neg_resp h))
instance : Neg R := ⟨neg⟩

theorem add_resp {a1 a2 b1 b2 : CauchySeq} (h1 : CauchySeq.equiv a1 a2) (h2 : CauchySeq.equiv b1 b2) :
    CauchySeq.equiv (CauchySeq.add a1 b1) (CauchySeq.add a2 b2) := fun ε hε => by
  rcases h1 (ε / 2) (Q.half_pos hε) with ⟨N1, hN1⟩
  rcases h2 (ε / 2) (Q.half_pos hε) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  change Q.abs ((a1.seq n + b1.seq n) - (a2.seq n + b2.seq n)) < ε
  have heq : (a1.seq n + b1.seq n) - (a2.seq n + b2.seq n) =
      (a1.seq n - a2.seq n) + (b1.seq n - b2.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
        Q.add_assoc, ← Q.add_assoc (b1.seq n), Q.add_comm (b1.seq n) (-a2.seq n),
        Q.add_assoc (-a2.seq n), ← Q.add_assoc]
  rw [heq]
  have hsum := Q.add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
    (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [Q.half_add_half] at hsum
  exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) hsum

def add : R → R → R :=
  Quotient.lift₂ (fun a b => Quotient.mk _ (CauchySeq.add a b))
    (fun _ _ _ _ h1 h2 => Quotient.sound (add_resp h1 h2))
instance : Add R := ⟨add⟩

def sub (a b : R) : R := a + (-b)
instance : Sub R := ⟨sub⟩

theorem mul_resp {a1 a2 b1 b2 : CauchySeq} (h1 : CauchySeq.equiv a1 a2) (h2 : CauchySeq.equiv b1 b2) :
    CauchySeq.equiv (CauchySeq.mul a1 b1) (CauchySeq.mul a2 b2) := fun ε hε => by
  rcases b1.bounded with ⟨Bb, hBb, hBb_le⟩
  rcases a2.bounded with ⟨Ba, hBa, hBa_le⟩
  rcases h1 ((ε / 2) * Q.inv Bb) (Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBb)) with ⟨N1, hN1⟩
  rcases h2 ((ε / 2) * Q.inv Ba) (Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBa)) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  change Q.abs (a1.seq n * b1.seq n - a2.seq n * b2.seq n) < ε
  have heq : a1.seq n * b1.seq n - a2.seq n * b2.seq n =
      (a1.seq n - a2.seq n) * b1.seq n + a2.seq n * (b1.seq n - b2.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
        Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg,
        Q.add_assoc, ← Q.add_assoc (-(a2.seq n * b1.seq n)), Q.neg_add_cancel, Q.zero_add]
  rw [heq]
  have htri := Q.abs_add_le ((a1.seq n - a2.seq n) * b1.seq n) (a2.seq n * (b1.seq n - b2.seq n))
  rw [Q.abs_mul, Q.abs_mul] at htri
  have t1 : Q.abs (a1.seq n - a2.seq n) * Q.abs (b1.seq n) < ε / 2 := by
    have ha := Q.mul_le_mul_of_nonneg_left (hBb_le n) (Q.abs_nonneg (a1.seq n - a2.seq n))
    have hb := Q.mul_lt_mul_of_pos_right (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)) hBb
    rw [Q.mul_assoc, Q.mul_comm (Q.inv Bb) Bb, Q.mul_inv_cancel (fun h => hBb.2 h.symm), Q.mul_one] at hb
    exact Q.lt_of_le_of_lt ha hb
  have t2 : Q.abs (a2.seq n) * Q.abs (b1.seq n - b2.seq n) < ε / 2 := by
    have ha := Q.mul_le_mul_of_nonneg_right (hBa_le n) (Q.abs_nonneg (b1.seq n - b2.seq n))
    have hb := Q.mul_lt_mul_of_pos_left (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)) hBa
    have hr : Ba * (ε / 2 * Q.inv Ba) = ε / 2 := by
      rw [Q.mul_comm (ε / 2), ← Q.mul_assoc, Q.mul_inv_cancel (fun h => hBa.2 h.symm), Q.one_mul]
    rw [hr] at hb
    exact Q.lt_of_le_of_lt ha hb
  have hsum := Q.add_lt_add t1 t2
  rw [Q.half_add_half] at hsum
  exact Q.lt_of_le_of_lt htri hsum

def mul : R → R → R :=
  Quotient.lift₂ (fun a b => Quotient.mk _ (CauchySeq.mul a b))
    (fun _ _ _ _ h1 h2 => Quotient.sound (mul_resp h1 h2))
instance : Mul R := ⟨mul⟩

theorem abs_resp {a b : CauchySeq} (h : CauchySeq.equiv a b) :
    CauchySeq.equiv (CauchySeq.abs a) (CauchySeq.abs b) := fun ε hε => by
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => Q.lt_of_le_of_lt (Q.abs_sub_abs_le _ _) (hN n hn)⟩

def abs : R → R :=
  Quotient.lift (fun a => Quotient.mk _ (CauchySeq.abs a)) (fun _ _ h => Quotient.sound (abs_resp h))

theorem lt_resp_imp {a1 a2 b1 b2 : CauchySeq}
    (h1 : CauchySeq.equiv a1 a2) (h2 : CauchySeq.equiv b1 b2)
    (hlt : CauchySeq.lt a1 b1) : CauchySeq.lt a2 b2 := by
  rcases hlt with ⟨ε, hε, N0, hN0⟩
  have hε4 : 0 < (ε / 2) / 2 := Q.half_pos (Q.half_pos hε)
  rcases h1 _ hε4 with ⟨N1, hN1⟩
  rcases h2 _ hε4 with ⟨N2, hN2⟩
  refine ⟨ε / 2, Q.half_pos hε, Nat.max N0 (Nat.max N1 N2), fun n hn => ?_⟩
  have hn0 := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn1 := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hn2 := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hn)
  have ha : a2.seq n - a1.seq n ≤ (ε / 2) / 2 := by
    have h1n := hN1 n hn1
    rw [Q.abs_sub_comm] at h1n
    exact (Q.abs_le.mp h1n.1).2
  have hb : b1.seq n - b2.seq n ≤ (ε / 2) / 2 := (Q.abs_le.mp (hN2 n hn2).1).2
  have hc := hN0 n hn0
  -- a2 + ε/2 ≤ (a1 + ε/4) + ε/2 = a1 + 3ε/4 ≤ b1 - ε/4 ≤ b2
  have h_a2 : a2.seq n ≤ a1.seq n + (ε / 2) / 2 := by
    have := Q.add_le_add_right ha (a1.seq n)
    rwa [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero, Q.add_comm] at this
  have h_b1 : b1.seq n ≤ b2.seq n + (ε / 2) / 2 := by
    have := Q.add_le_add_right hb (b2.seq n)
    rwa [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero, Q.add_comm] at this
  have hsum : a2.seq n + ε / 2 + (ε / 2) / 2 ≤ b2.seq n + (ε / 2) / 2 := by
    have hstep1 : a2.seq n + ε / 2 + (ε / 2) / 2 ≤ (a1.seq n + (ε / 2) / 2) + ε / 2 + (ε / 2) / 2 :=
      Q.add_le_add_right (Q.add_le_add_right h_a2 _) _
    have hstep2 : (a1.seq n + (ε / 2) / 2) + ε / 2 + (ε / 2) / 2 = a1.seq n + ε := by
      rw [Q.add_assoc, Q.add_assoc, Q.add_comm (ε / 2), ← Q.add_assoc ((ε / 2) / 2),
          Q.half_add_half, Q.half_add_half]
    rw [hstep2] at hstep1
    exact Q.le_trans hstep1 (Q.le_trans hc h_b1)
  have hfin := Q.add_le_add_right hsum (-((ε / 2) / 2))
  rwa [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at hfin

theorem lt_resp {a1 a2 b1 b2 : CauchySeq}
    (h1 : CauchySeq.equiv a1 a2) (h2 : CauchySeq.equiv b1 b2) :
    CauchySeq.lt a1 b1 = CauchySeq.lt a2 b2 :=
  propext ⟨lt_resp_imp h1 h2, lt_resp_imp (CauchySeq.equiv_symm h1) (CauchySeq.equiv_symm h2)⟩

def lt : R → R → Prop := Quotient.lift₂ CauchySeq.lt (fun _ _ _ _ h1 h2 => lt_resp h1 h2)
instance : LT R := ⟨lt⟩

def le (a b : R) : Prop := ¬(b < a)
instance : LE R := ⟨le⟩

-- Ring laws on R
theorem add_comm (a b : R) : a + b = b + a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((_ + _) - (_ + _)) < ε
  rw [Q.add_comm, Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]; exact hε

theorem add_assoc (a b c : R) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (((_ + _) + _) - (_ + (_ + _))) < ε
  rw [Q.add_assoc, Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]; exact hε

theorem zero_add (a : R) : (0 : R) + a = a := by
  induction a using Quotient.ind
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((0 + _) - _) < ε
  rw [Q.zero_add, Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]; exact hε

theorem add_zero (a : R) : a + (0 : R) = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : R) : a + (-a) = 0 := by
  induction a using Quotient.ind
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((_ + -_) - 0) < ε
  rw [Q.add_neg_cancel, Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]; exact hε

theorem neg_add_cancel (a : R) : (-a) + a = 0 := by rw [add_comm, add_neg_cancel]

theorem mul_comm (a b : R) : a * b = b * a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((_ * _) - (_ * _)) < ε
  rw [Q.mul_comm, Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]; exact hε

theorem mul_assoc (a b c : R) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (((_ * _) * _) - (_ * (_ * _))) < ε
  rw [Q.mul_assoc, Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]; exact hε

theorem one_mul (a : R) : (1 : R) * a = a := by
  induction a using Quotient.ind
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((1 * _) - _) < ε
  rw [Q.one_mul, Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]; exact hε

theorem mul_one (a : R) : a * (1 : R) = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : R) : (0 : R) * a = 0 := by
  induction a using Quotient.ind
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((0 * _) - 0) < ε
  rw [Q.zero_mul, Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]; exact hε

theorem mul_zero (a : R) : a * (0 : R) = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : R) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (_ * (_ + _) - (_ * _ + _ * _)) < ε
  rw [Q.left_distrib, Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]; exact hε

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl
theorem sub_self (a : R) : a - a = 0 := add_neg_cancel a
theorem neg_zero : -(0 : R) = 0 := by
  have h := add_neg_cancel (0 : R); rw [zero_add] at h; exact h
theorem neg_neg (a : R) : -(-a) = a := by
  calc -(-a) = -(-a) + 0 := (add_zero _).symm
    _ = -(-a) + ((-a) + a) := by rw [neg_add_cancel]
    _ = (-(-a) + (-a)) + a := (add_assoc _ _ _).symm
    _ = 0 + a := by rw [neg_add_cancel]
    _ = a := zero_add a

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by rw [← right_distrib, add_neg_cancel, zero_mul]
  calc (-a) * b = 0 + (-a) * b := (zero_add _).symm
    _ = (-(a * b) + a * b) + (-a) * b := by rw [neg_add_cancel]
    _ = -(a * b) + (a * b + (-a) * b) := add_assoc _ _ _
    _ = -(a * b) + 0 := by rw [h]
    _ = -(a * b) := add_zero _

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_add (a b : R) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + ((-a) + (-b)) = 0 := by
    rw [add_assoc, ← add_assoc b, add_comm b (-a), add_assoc (-a), ← add_assoc,
        add_neg_cancel, add_neg_cancel, add_zero]
  calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + ((-a) + (-b))) := by rw [h]
    _ = (-(a + b) + (a + b)) + ((-a) + (-b)) := (add_assoc _ _ _).symm
    _ = 0 + ((-a) + (-b)) := by rw [neg_add_cancel]
    _ = (-a) + (-b) := zero_add _

theorem neg_sub (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

-- Order laws on R
theorem lt_irrefl (a : R) : ¬(a < a) := by
  induction a using Quotient.ind; rename_i a
  intro ⟨ε, hε, N, hN⟩
  have h := hN N (Nat.le_refl N)
  have h1 := Q.add_le_add_left h (-a.seq N)
  rw [← Q.add_assoc, Q.neg_add_cancel, Q.zero_add] at h1
  exact Q.lt_iff_not_le.mp hε h1

theorem lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  rename_i a b c
  rcases h1 with ⟨ε1, hε1, N1, hN1⟩
  rcases h2 with ⟨ε2, hε2, N2, hN2⟩
  refine ⟨ε1 + ε2, Q.lt_trans hε1 (by
    have := Q.add_lt_add_left hε2 ε1; rwa [Q.add_zero] at this), Nat.max N1 N2, fun n hn => ?_⟩
  have t1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have t2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have t3 := Q.add_le_add_right t1 ε2
  rw [Q.add_assoc] at t3
  exact Q.le_trans t3 t2

theorem lt_asymm {a b : R} (h : a < b) : ¬(b < a) := fun h2 => lt_irrefl a (lt_trans h h2)

theorem lt_trichotomy (a b : R) : a < b ∨ a = b ∨ b < a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  rename_i a b
  by_cases heq : CauchySeq.equiv a b
  · exact Or.inr (Or.inl (Quotient.sound heq))
  · unfold CauchySeq.equiv at heq
    have hnot : ∃ ε : Q, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ¬(Q.abs (a.seq n - b.seq n) < ε) := by
      apply Classical.byContradiction; intro h; apply heq; intro ε hε
      apply Classical.byContradiction; intro hN; apply h; refine ⟨ε, hε, fun N => ?_⟩
      apply Classical.byContradiction; intro hn; apply hN; refine ⟨N, fun n hle => ?_⟩
      apply Classical.byContradiction; intro hlt; exact hn ⟨n, hle, hlt⟩
    rcases hnot with ⟨ε, hε, hinf⟩
    have hε4 : 0 < (ε / 2) / 2 := Q.half_pos (Q.half_pos hε)
    rcases a.isCauchy _ hε4 with ⟨Na, hNa⟩
    rcases b.isCauchy _ hε4 with ⟨Nb, hNb⟩
    rcases hinf (Nat.max Na Nb) with ⟨k, hk, hbig⟩
    have hge : ε ≤ Q.abs (a.seq k - b.seq k) := Q.le_of_not_lt hbig
    have hka : Na ≤ k := Nat.le_trans (Nat.le_max_left _ _) hk
    have hkb : Nb ≤ k := Nat.le_trans (Nat.le_max_right _ _) hk
    rcases Q.le_total 0 (a.seq k - b.seq k) with hpos | hneg
    · -- b < a
      right; right
      rw [Q.abs_eq_self hpos] at hge
      refine ⟨ε / 2, Q.half_pos hε, Nat.max Na Nb, fun n hn => ?_⟩
      have hna := Nat.le_trans (Nat.le_max_left _ _) hn
      have hnb := Nat.le_trans (Nat.le_max_right _ _) hn
      have ha_diff : a.seq k - a.seq n ≤ (ε / 2) / 2 := (Q.abs_le.mp (hNa k n hka hna).1).2
      have hb_diff : b.seq n - b.seq k ≤ (ε / 2) / 2 := (Q.abs_le.mp (hNb n k hnb hkb).1).2
      have hsum : (a.seq k - a.seq n) + (b.seq n - b.seq k) ≤ ε / 2 := by
        have := Q.add_le_add ha_diff hb_diff; rwa [Q.half_add_half] at this
      have halg : b.seq n + ε / 2 + ((a.seq k - a.seq n) + (b.seq n - b.seq k)) ≤
          a.seq n + ((a.seq k - a.seq n) + (b.seq n - b.seq k)) := by
        have hstep1 : b.seq n + ε / 2 + ((a.seq k - a.seq n) + (b.seq n - b.seq k)) ≤
            b.seq n + ε := by
          have h := Q.add_le_add_left hsum (b.seq n + ε / 2)
          have hr : b.seq n + ε / 2 + ε / 2 = b.seq n + ε := by rw [Q.add_assoc, Q.half_add_half]
          rwa [hr] at h
        have hstep2 : b.seq n + ε ≤ b.seq n + (a.seq k - b.seq k) := Q.add_le_add_left hge _
        have heq_r : a.seq n + ((a.seq k - a.seq n) + (b.seq n - b.seq k)) =
            b.seq n + (a.seq k - b.seq k) := by
          rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
              ← Q.add_assoc (a.seq n), Q.add_comm (a.seq k) (-a.seq n),
              ← Q.add_assoc (a.seq n), Q.add_neg_cancel, Q.zero_add,
              Q.add_comm (a.seq k), ← Q.add_assoc, Q.add_assoc (b.seq n),
              Q.add_comm (-b.seq k) (a.seq k), ← Q.add_assoc]
        rw [heq_r]; exact Q.le_trans hstep1 hstep2
      have hfin := Q.add_le_add_right halg (-((a.seq k - a.seq n) + (b.seq n - b.seq k)))
      rwa [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at hfin
    · -- a < b
      left
      rw [Q.abs_eq_neg hneg, Q.neg_sub] at hge
      refine ⟨ε / 2, Q.half_pos hε, Nat.max Na Nb, fun n hn => ?_⟩
      have hna := Nat.le_trans (Nat.le_max_left _ _) hn
      have hnb := Nat.le_trans (Nat.le_max_right _ _) hn
      have ha_diff : a.seq n - a.seq k ≤ (ε / 2) / 2 := (Q.abs_le.mp (hNa n k hna hka).1).2
      have hb_diff : b.seq k - b.seq n ≤ (ε / 2) / 2 := (Q.abs_le.mp (hNb k n hkb hnb).1).2
      have hsum : (a.seq n - a.seq k) + (b.seq k - b.seq n) ≤ ε / 2 := by
        have := Q.add_le_add ha_diff hb_diff; rwa [Q.half_add_half] at this
      have halg : a.seq n + ε / 2 + ((a.seq n - a.seq k) + (b.seq k - b.seq n)) ≤
          b.seq n + ((a.seq n - a.seq k) + (b.seq k - b.seq n)) := by
        have hstep1 : a.seq n + ε / 2 + ((a.seq n - a.seq k) + (b.seq k - b.seq n)) ≤
            a.seq n + ε := by
          have h := Q.add_le_add_left hsum (a.seq n + ε / 2)
          have hr : a.seq n + ε / 2 + ε / 2 = a.seq n + ε := by rw [Q.add_assoc, Q.half_add_half]
          rwa [hr] at h
        have hstep2 : a.seq n + ε ≤ a.seq n + (b.seq k - a.seq k) := Q.add_le_add_left hge _
        have heq_r : b.seq n + ((a.seq n - a.seq k) + (b.seq k - b.seq n)) =
            a.seq n + (b.seq k - a.seq k) := by
          rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
              Q.add_comm (a.seq n + -a.seq k), ← Q.add_assoc (b.seq n),
              Q.add_comm (b.seq k) (-b.seq n), ← Q.add_assoc (b.seq n),
              Q.add_neg_cancel, Q.zero_add, Q.add_comm (b.seq k),
              Q.add_assoc, Q.add_comm (-a.seq k) (b.seq k)]
        rw [heq_r]; exact Q.le_trans hstep1 hstep2
      have hfin := Q.add_le_add_right halg (-((a.seq n - a.seq k) + (b.seq k - b.seq n)))
      rwa [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at hfin

theorem le_refl (a : R) : a ≤ a := lt_irrefl a
theorem le_of_lt {a b : R} (h : a < b) : a ≤ b := lt_asymm h
theorem le_antisymm {a b : R} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact absurd h h2
  · exact h
  · exact absurd h h1

theorem le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact Or.inl (le_of_lt h)
  · exact Or.inl (le_refl a)
  · exact Or.inr (le_of_lt h)

theorem lt_iff_not_le {a b : R} : a < b ↔ ¬(b ≤ a) := by
  constructor
  · intro h hle; exact hle h
  · intro hnot; exact Classical.byContradiction hnot

theorem le_trans {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  intro hca
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact h2 (lt_trans hca hab)
  · exact h2 hca
  · exact h1 hba

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact lt_trans hab h2
  · exact h2
  · exact absurd hba h1

theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases lt_trichotomy b c with hbc | rfl | hcb
  · exact lt_trans h1 hbc
  · exact h1
  · exact absurd hcb h2

theorem add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  rename_i a b c
  rcases h with ⟨ε, hε, N, hN⟩
  refine ⟨ε, hε, N, fun n hn => ?_⟩
  change (a.seq n + c.seq n) + ε ≤ b.seq n + c.seq n
  rw [Q.add_assoc, Q.add_comm (c.seq n) ε, ← Q.add_assoc]
  exact Q.add_le_add_right (hN n hn) (c.seq n)

theorem add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [add_comm c a, add_comm c b]; exact add_lt_add_right h c

theorem add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  intro hlt
  have h1 := add_lt_add_right hlt (-c)
  rw [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at h1
  exact h h1

theorem add_le_add_left {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b := by
  rw [add_comm c a, add_comm c b]; exact add_le_add_right h c

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  induction a using Quotient.ind; induction b using Quotient.ind
  rename_i a b
  rcases ha with ⟨ε1, hε1, N1, hN1⟩
  rcases hb with ⟨ε2, hε2, N2, hN2⟩
  refine ⟨ε1 * ε2, Q.mul_pos hε1 hε2, Nat.max N1 N2, fun n hn => ?_⟩
  change 0 + ε1 * ε2 ≤ a.seq n * b.seq n
  rw [Q.zero_add]
  have t1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have t2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  change 0 + ε1 ≤ a.seq n at t1; rw [Q.zero_add] at t1
  change 0 + ε2 ≤ b.seq n at t2; rw [Q.zero_add] at t2
  exact Q.le_trans (Q.mul_le_mul_of_nonneg_right t1 hε2.1)
    (Q.mul_le_mul_of_nonneg_left t2 (Q.le_trans hε1.1 t1))

theorem mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases lt_trichotomy 0 a with ha' | rfl | ha'
  · rcases lt_trichotomy 0 b with hb' | rfl | hb'
    · exact le_of_lt (mul_pos ha' hb')
    · rw [mul_zero]; exact le_refl 0
    · exact absurd hb' hb
  · rw [zero_mul]; exact le_refl 0
  · exact absurd ha' ha

theorem mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have hdiff : 0 < b - a := by
    have := add_lt_add_right h (-a); rwa [add_neg_cancel] at this
  have hprod : 0 < c * (b - a) := mul_pos hc hdiff
  rw [sub_eq_add_neg, left_distrib, mul_neg] at hprod
  have hfin := add_lt_add_right hprod (c * a)
  rwa [zero_add, add_assoc, neg_add_cancel, add_zero] at hfin

theorem mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hdiff : 0 ≤ b - a := by
    have := add_le_add_right h (-a); rwa [add_neg_cancel] at this
  have hprod : 0 ≤ c * (b - a) := mul_nonneg hc hdiff
  rw [sub_eq_add_neg, left_distrib, mul_neg] at hprod
  have hfin := add_le_add_right hprod (c * a)
  rwa [zero_add, add_assoc, neg_add_cancel, add_zero] at hfin

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem zero_lt_one : (0 : R) < 1 :=
  ⟨1, Q.zero_lt_one, 0, fun _ _ => by change (0 : Q) + 1 ≤ 1; rw [Q.zero_add]; exact Q.le_refl 1⟩

theorem ofQ_add (p q : Q) : ofQ (p + q) = ofQ p + ofQ q := by
  apply Quotient.sound; intro ε hε; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs ((p + q) - (p + q)) < ε; rw [Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]; exact hε

theorem ofQ_mul (p q : Q) : ofQ (p * q) = ofQ p * ofQ q := by
  apply Quotient.sound; intro ε hε; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs ((p * q) - (p * q)) < ε; rw [Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]; exact hε

theorem ofQ_lt {p q : Q} (h : p < q) : ofQ p < ofQ q := by
  refine ⟨q - p, ?_, 0, fun _ _ => ?_⟩
  · have := Q.add_lt_add_right h (-p); rwa [Q.add_neg_cancel] at this
  · change p + (q - p) ≤ q
    rw [Q.sub_eq_add_neg, Q.add_comm q (-p), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
    exact Q.le_refl q

theorem ofQ_le {p q : Q} (h : p ≤ q) : ofQ p ≤ ofQ q := by
  rcases Q.le_total q p with hqp | _
  · rw [Q.le_antisymm h hqp]; exact le_refl _
  · intro hlt
    rcases hlt with ⟨ε, hε, N, hN⟩
    have h1 := hN N (Nat.le_refl N)
    change q + ε ≤ p at h1
    have h2 : q < p := Q.lt_of_lt_of_le (by
      have := Q.add_lt_add_left hε q; rwa [Q.add_zero] at this) h1
    exact Q.lt_iff_not_le.mp h2 h

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : R) < ofNat n := ofQ_lt (Q.ofNat_pos hn)

-- Multiplicative inverse on R (via classical choice on x ≠ 0)
theorem exists_inv {a : R} (ha : a ≠ 0) : ∃ b : R, a * b = 1 := by
  induction a using Quotient.ind; rename_i a
  have hne : ¬CauchySeq.equiv a (CauchySeq.const 0) := fun h => ha (Quotient.sound h)
  have hpos_bound : ∃ δ : Q, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ Q.abs (a.seq n) := by
    have hnot : ∃ ε : Q, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ¬(Q.abs (a.seq n - 0) < ε) := by
      apply Classical.byContradiction; intro h; apply hne; intro ε hε
      apply Classical.byContradiction; intro hN; apply h; refine ⟨ε, hε, fun N => ?_⟩
      apply Classical.byContradiction; intro hn; apply hN; refine ⟨N, fun n hle => ?_⟩
      apply Classical.byContradiction; intro hlt; exact hn ⟨n, hle, hlt⟩
    rcases hnot with ⟨ε, hε, hinf⟩
    rcases a.isCauchy (ε / 2) (Q.half_pos hε) with ⟨N, hN⟩
    rcases hinf N with ⟨k, hk, hbig⟩
    rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero] at hbig
    have hk_ge : ε ≤ Q.abs (a.seq k) := Q.le_of_not_lt hbig
    refine ⟨ε / 2, Q.half_pos hε, N, fun n hn => ?_⟩
    have hdiff := (hN k n hk hn).1
    have htri : Q.abs (a.seq k) ≤ Q.abs (a.seq k - a.seq n) + Q.abs (a.seq n) := by
      have heq : a.seq k = (a.seq k - a.seq n) + a.seq n := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
      conv => lhs; rw [heq]
      exact Q.abs_add_le _ _
    have h1 := Q.le_trans hk_ge (Q.le_trans htri (Q.add_le_add_right hdiff _))
    have h2 := Q.add_le_add_left h1 (-(ε / 2))
    rw [← Q.add_assoc, Q.neg_add_cancel, Q.zero_add] at h2
    have h3 : -(ε / 2) + ε = ε / 2 := by
      calc -(ε / 2) + ε = -(ε / 2) + (ε / 2 + ε / 2) := by rw [Q.half_add_half]
        _ = (-(ε / 2) + ε / 2) + ε / 2 := (Q.add_assoc _ _ _).symm
        _ = ε / 2 := by rw [Q.neg_add_cancel, Q.zero_add]
    rwa [h3] at h2
  rcases hpos_bound with ⟨δ, hδ, N0, hN0⟩
  let invSeq : CauchySeq := {
    seq := fun n => if n < N0 then 0 else Q.inv (a.seq n)
    isCauchy := fun ε hε => by
      have hδ2 : 0 < δ * δ := Q.mul_pos hδ hδ
      rcases a.isCauchy (ε * (δ * δ)) (Q.mul_pos hε hδ2) with ⟨N1, hN1⟩
      refine ⟨Nat.max N0 N1, fun m n hm hn => ?_⟩
      have hm0 : ¬(m < N0) := Nat.not_lt.mpr (Nat.le_trans (Nat.le_max_left _ _) hm)
      have hn0 : ¬(n < N0) := Nat.not_lt.mpr (Nat.le_trans (Nat.le_max_left _ _) hn)
      simp only [hm0, hn0, ↓reduceIte]
      have ham_pos : 0 < Q.abs (a.seq m) := Q.lt_of_lt_of_le hδ (hN0 m (Nat.le_trans (Nat.le_max_left _ _) hm))
      have han_pos : 0 < Q.abs (a.seq n) := Q.lt_of_lt_of_le hδ (hN0 n (Nat.le_trans (Nat.le_max_left _ _) hn))
      have ham_ne : a.seq m ≠ 0 := fun h0 => by
        rw [h0, Q.abs_eq_self (Q.le_refl 0)] at ham_pos; exact Q.lt_irrefl 0 ham_pos
      have han_ne : a.seq n ≠ 0 := fun h0 => by
        rw [h0, Q.abs_eq_self (Q.le_refl 0)] at han_pos; exact Q.lt_irrefl 0 han_pos
      have heq : Q.inv (a.seq m) - Q.inv (a.seq n) =
          (a.seq n - a.seq m) * Q.inv (a.seq m) * Q.inv (a.seq n) := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.right_distrib, Q.right_distrib,
            Q.neg_mul, Q.neg_mul]
        have t1 : a.seq n * Q.inv (a.seq m) * Q.inv (a.seq n) = Q.inv (a.seq m) := by
          rw [Q.mul_assoc, Q.mul_comm (Q.inv (a.seq m)), ← Q.mul_assoc, Q.mul_inv_cancel han_ne, Q.one_mul]
        have t2 : a.seq m * Q.inv (a.seq m) * Q.inv (a.seq n) = Q.inv (a.seq n) := by
          rw [Q.mul_inv_cancel ham_ne, Q.one_mul]
        rw [t1, t2]
      rw [heq, Q.abs_mul, Q.abs_mul, Q.abs_sub_comm]
      have hinv_abs : ∀ x : Q, x ≠ 0 → Q.abs (Q.inv x) = Q.inv (Q.abs x) := fun x hx => by
        have hxpos : 0 < Q.abs x := by
          rcases Q.le_total 0 x with h | h
          · rw [Q.abs_eq_self h]; exact ⟨h, fun h0 => hx h0.symm⟩
          · rw [Q.abs_eq_neg h]; refine ⟨by have := Q.neg_le_neg h; rwa [Q.neg_zero] at this, fun h0 => hx ?_⟩
            have hneg0 := congrArg (fun z => -z) h0.symm
            rwa [Q.neg_neg, Q.neg_zero] at hneg0
        have h1 : Q.abs x * Q.abs (Q.inv x) = 1 := by
          rw [← Q.abs_mul, Q.mul_inv_cancel hx, Q.abs_eq_self Q.zero_lt_one.1]
        calc Q.abs (Q.inv x) = 1 * Q.abs (Q.inv x) := (Q.one_mul _).symm
          _ = (Q.inv (Q.abs x) * Q.abs x) * Q.abs (Q.inv x) := by
              rw [Q.mul_comm (Q.inv (Q.abs x)), Q.mul_inv_cancel (fun h => hxpos.2 h.symm)]
          _ = Q.inv (Q.abs x) * (Q.abs x * Q.abs (Q.inv x)) := Q.mul_assoc _ _ _
          _ = Q.inv (Q.abs x) * 1 := by rw [h1]
          _ = Q.inv (Q.abs x) := Q.mul_one _
      rw [hinv_abs _ ham_ne, hinv_abs _ han_ne]
      have hle_inv : ∀ x : Q, δ ≤ x → Q.inv x ≤ Q.inv δ := fun x hx => by
        have hxpos := Q.lt_of_lt_of_le hδ hx
        have h1 := Q.mul_le_mul_of_nonneg_left hx (Q.mul_pos (Q.inv_pos hxpos) (Q.inv_pos hδ)).1
        have hl : Q.inv x * Q.inv δ * δ = Q.inv x := by
          rw [Q.mul_assoc, Q.mul_comm (Q.inv δ), Q.mul_inv_cancel (fun h => hδ.2 h.symm), Q.mul_one]
        have hr : Q.inv x * Q.inv δ * x = Q.inv δ := by
          rw [Q.mul_comm (Q.inv x), Q.mul_assoc, Q.mul_comm (Q.inv x), Q.mul_inv_cancel (fun h => hxpos.2 h.symm), Q.mul_one]
        rwa [hl, hr] at h1
      have hm_inv := hle_inv _ (hN0 m (Nat.le_trans (Nat.le_max_left _ _) hm))
      have hn_inv := hle_inv _ (hN0 n (Nat.le_trans (Nat.le_max_left _ _) hn))
      have hprod_le : Q.abs (a.seq m - a.seq n) * Q.inv (Q.abs (a.seq m)) * Q.inv (Q.abs (a.seq n)) ≤
          Q.abs (a.seq m - a.seq n) * Q.inv δ * Q.inv δ :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.mul_le_mul_of_nonneg_left hm_inv (Q.abs_nonneg _)) (Q.inv_pos han_pos).1)
          (Q.mul_le_mul_of_nonneg_left hn_inv (Q.mul_nonneg (Q.abs_nonneg _) (Q.inv_pos hδ).1))
      have hlt_eps : Q.abs (a.seq m - a.seq n) * Q.inv δ * Q.inv δ < ε := by
        have hdiff := hN1 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
        have h1 := Q.mul_lt_mul_of_pos_right (Q.mul_lt_mul_of_pos_right hdiff (Q.inv_pos hδ)) (Q.inv_pos hδ)
        have hr : ε * (δ * δ) * Q.inv δ * Q.inv δ = ε := by
          rw [Q.mul_assoc ε, Q.mul_assoc ε, Q.mul_assoc δ, Q.mul_inv_cancel (fun h => hδ.2 h.symm),
              Q.mul_one, Q.mul_inv_cancel (fun h => hδ.2 h.symm), Q.mul_one]
        rwa [hr] at h1
      exact Q.lt_of_le_of_lt hprod_le hlt_eps
  }
  refine ⟨Quotient.mk _ invSeq, Quotient.sound (fun ε hε => ⟨N0, fun n hn => ?_⟩)⟩
  change Q.abs (a.seq n * (if n < N0 then 0 else Q.inv (a.seq n)) - 1) < ε
  have hn' : ¬(n < N0) := Nat.not_lt.mpr hn
  simp only [hn', ↓reduceIte]
  have han_pos : 0 < Q.abs (a.seq n) := Q.lt_of_lt_of_le hδ (hN0 n hn)
  have han_ne : a.seq n ≠ 0 := fun h0 => by
    rw [h0, Q.abs_eq_self (Q.le_refl 0)] at han_pos; exact Q.lt_irrefl 0 han_pos
  rw [Q.mul_inv_cancel han_ne, Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]
  exact hε

noncomputable def inv (a : R) : R :=
  @dite R (a = 0) (Classical.propDecidable _) (fun _ => 0) (fun h => Classical.choose (exists_inv h))

theorem mul_inv_cancel {a : R} (ha : a ≠ 0) : a * inv a = 1 := by
  unfold inv; simp only [ha, ↓reduceDIte]
  exact Classical.choose_spec (exists_inv ha)

noncomputable def div (a b : R) : R := a * inv b
noncomputable instance : Div R := ⟨div⟩

theorem inv_pos {a : R} (ha : 0 < a) : 0 < inv a := by
  have ha0 : a ≠ 0 := fun h0 => lt_irrefl 0 (h0 ▸ ha)
  rcases lt_trichotomy 0 (inv a) with h | h | h
  · exact h
  · exfalso
    have h1 := mul_inv_cancel ha0
    rw [← h, mul_zero] at h1
    exact lt_irrefl 0 (h1.symm ▸ zero_lt_one)
  · exfalso
    have hneg : 0 < -inv a := by
      have := add_lt_add_right h (-inv a); rwa [add_neg_cancel, zero_add] at this
    have h1 : 0 < a * (-inv a) := mul_pos ha hneg
    rw [mul_neg, mul_inv_cancel ha0] at h1
    have h2 := add_lt_add_right h1 1
    rw [zero_add, neg_add_cancel] at h2
    exact lt_asymm zero_lt_one h2

theorem div_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  mul_pos ha (inv_pos hb)

def pow (a : R) : Nat → R
  | 0 => 1
  | n + 1 => pow a n * a

instance : HPow R Nat R := ⟨pow⟩

theorem pow_zero (a : R) : a ^ 0 = 1 := rfl
theorem pow_succ (a : R) (n : Nat) : a ^ (n + 1) = a ^ n * a := rfl
theorem pow_one (a : R) : a ^ 1 = a := one_mul a

theorem pow_add (a : R) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ k ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

theorem pow_mul (a : R) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero, pow_zero]
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_succ, ih]

theorem mul_pow (a b : R) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, mul_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ih]
    rw [mul_assoc (a ^ k), ← mul_assoc (b ^ k), mul_comm (b ^ k) a, mul_assoc a, ← mul_assoc]

theorem pow_nonneg {a : R} (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ a ^ n
  | 0 => le_of_lt zero_lt_one
  | n + 1 => mul_nonneg (pow_nonneg ha n) ha

theorem pow_pos {a : R} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => zero_lt_one
  | n + 1 => mul_pos (pow_pos ha n) ha

theorem pow_le_pow_left {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => le_refl 1
  | n + 1 => by
    have hb : 0 ≤ b := le_trans ha hab
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left ha hab n) ha)
      (mul_le_mul_of_nonneg_left hab (pow_nonneg hb n))

theorem pow_lt_pow_left {a b : R} (ha : 0 ≤ a) (hab : a < b) : ∀ {n : Nat}, 0 < n → a ^ n < b ^ n
  | 0, hn => absurd hn (Nat.lt_irrefl 0)
  | 1, _ => by rwa [pow_one, pow_one]
  | n + 2, _ => by
    have hb : 0 < b := lt_of_le_of_lt ha hab
    have ih := pow_lt_pow_left ha hab (Nat.succ_pos n)
    have h1 : a ^ (n + 1) * a ≤ b ^ (n + 1) * a := mul_le_mul_of_nonneg_right (le_of_lt ih) ha
    have h2 : b ^ (n + 1) * a < b ^ (n + 1) * b := mul_lt_mul_of_pos_left hab (pow_pos hb (n + 1))
    exact lt_of_le_of_lt h1 h2

theorem le_of_pow_le_pow {a b : R} (_ha : 0 ≤ a) (hb : 0 ≤ b) {n : Nat} (hn : 0 < n)
    (h : a ^ n ≤ b ^ n) : a ≤ b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact le_of_lt hlt
  · exact le_refl a
  · exfalso; exact h (pow_lt_pow_left hb hgt hn)

theorem exists_nat_gt (a : R) : ∃ n : Nat, a < ofNat n := by
  induction a using Quotient.ind; rename_i a
  rcases a.bounded with ⟨B, _, hB⟩
  rcases Q.exists_nat_gt (B + 1) with ⟨n, hn⟩
  refine ⟨n, 1, Q.zero_lt_one, 0, fun k _ => ?_⟩
  change a.seq k + 1 ≤ Q.ofNat n
  have h1 := Q.le_trans (Q.le_abs_self (a.seq k)) (hB k)
  exact Q.le_trans (Q.add_le_add_right h1 1) hn.1

theorem le_of_forall_pos_le_add {a b : R} (h : ∀ ε : R, 0 < ε → a ≤ b + ε) : a ≤ b := by
  intro hlt
  have hdiff : 0 < a - b := by
    have := add_lt_add_right hlt (-b); rwa [add_neg_cancel] at this
  have h2 : (0 : R) < 2 := ofNat_pos (Nat.succ_pos 1)
  have hε : 0 < (a - b) / 2 := div_pos hdiff h2
  have hle := h ((a - b) / 2) hε
  have hhalf : (a - b) / 2 + (a - b) / 2 = a - b := by
    change (a - b) * inv 2 + (a - b) * inv 2 = a - b
    rw [← left_distrib]
    have h11 : (1 : R) + 1 = 2 := by
      change ofQ 1 + ofQ 1 = ofQ 2
      rw [← ofQ_add]; exact congrArg ofQ (Q.ofNat_add 1 1).symm
    have hi : inv (2 : R) + inv 2 = 1 := by
      calc inv 2 + inv 2 = 1 * inv 2 + 1 * inv 2 := by rw [one_mul]
        _ = (1 + 1) * inv 2 := (right_distrib _ _ _).symm
        _ = 2 * inv 2 := by rw [h11]
        _ = 1 := mul_inv_cancel (fun h0 => lt_irrefl 0 (h0 ▸ h2))
    rw [hi, mul_one]
  have hlt2 : b + (a - b) / 2 < a := by
    have h1 : (a - b) / 2 < a - b := by
      have := add_lt_add_left hε ((a - b) / 2); rwa [add_zero, hhalf] at this
    have h2' := add_lt_add_left h1 b
    have hsum : b + (a - b) = a := by
      rw [sub_eq_add_neg, add_comm a (-b), ← add_assoc, add_neg_cancel, zero_add]
    rwa [hsum] at h2'
  exact hle hlt2

-- Convenience lemmas on R
theorem ofNat_add (m n : Nat) : (ofNat (m + n) : R) = ofNat m + ofNat n := by
  unfold ofNat; rw [← ofQ_add, Q.ofNat_add]

theorem ofNat_mul (m n : Nat) : (ofNat (m * n) : R) = ofNat m * ofNat n := by
  unfold ofNat; rw [← ofQ_mul, Q.ofNat_mul]

theorem ofNat_nonneg (n : Nat) : (0 : R) ≤ ofNat n := by
  rcases Nat.eq_zero_or_pos n with rfl | hp
  · exact le_refl 0
  · exact le_of_lt (ofNat_pos hp)

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : (ofNat m : R) ≤ ofNat n := by
  have h1 : n = m + (n - m) := (Nat.add_sub_of_le h).symm
  rw [h1, ofNat_add]
  have := add_le_add_left (ofNat_nonneg (n - m)) (ofNat m)
  rwa [add_zero] at this

theorem ofNat_ne_zero {n : Nat} (hn : 0 < n) : (ofNat n : R) ≠ 0 :=
  fun h => lt_irrefl 0 (h ▸ ofNat_pos hn)

theorem div_self {a : R} (ha : a ≠ 0) : a / a = 1 := mul_inv_cancel ha

theorem mul_div_cancel {a b : R} (hb : b ≠ 0) : (a * b) / b = a := by
  change (a * b) * inv b = a
  rw [mul_assoc, mul_inv_cancel hb, mul_one]

theorem div_mul_cancel {a b : R} (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * inv b) * b = a
  rw [mul_assoc, mul_comm (inv b) b, mul_inv_cancel hb, mul_one]

theorem neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right h (-a + -b)
  have hl : a + (-a + -b) = -b := by rw [← add_assoc, add_neg_cancel, zero_add]
  have hr : b + (-a + -b) = -a := by rw [add_comm (-a) (-b), ← add_assoc, add_neg_cancel, zero_add]
  rwa [hl, hr] at h1

theorem sub_nonneg {a b : R} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := add_le_add_right h b
    rwa [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
  · intro h
    have h1 := add_le_add_right h (-b)
    rwa [add_neg_cancel] at h1

theorem sub_pos {a b : R} : 0 < a - b ↔ b < a := by
  constructor
  · intro h
    have h1 := add_lt_add_right h b
    rwa [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
  · intro h
    have h1 := add_lt_add_right h (-b)
    rwa [add_neg_cancel] at h1

theorem half_pos {a : R} (ha : 0 < a) : 0 < a / 2 :=
  div_pos ha (ofNat_pos (Nat.succ_pos 1))

theorem half_add_half (a : R) : a / 2 + a / 2 = a := by
  change a * inv 2 + a * inv 2 = a
  rw [← left_distrib]
  have h2 : (0 : R) < 2 := ofNat_pos (Nat.succ_pos 1)
  have h11 : (1 : R) + 1 = 2 := by
    change ofNat 1 + ofNat 1 = ofNat 2; exact (ofNat_add 1 1).symm
  have hi : inv (2 : R) + inv 2 = 1 := by
    calc inv 2 + inv 2 = 1 * inv 2 + 1 * inv 2 := by rw [one_mul]
      _ = (1 + 1) * inv 2 := (right_distrib _ _ _).symm
      _ = 2 * inv 2 := by rw [h11]
      _ = 1 := mul_inv_cancel (fun h0 => lt_irrefl 0 (h0 ▸ h2))
  rw [hi, mul_one]

theorem min_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : ∃ c : R, 0 < c ∧ c ≤ a ∧ c ≤ b := by
  rcases le_total a b with h | h
  · exact ⟨a, ha, le_refl a, h⟩
  · exact ⟨b, hb, h, le_refl b⟩

noncomputable def absR (a : R) : R :=
  @ite R (0 ≤ a) (Classical.propDecidable _) a (-a)

theorem absR_of_nonneg {a : R} (h : 0 ≤ a) : absR a = a := by
  unfold absR; simp only [h, ↓reduceIte]

theorem absR_of_nonpos {a : R} (h : a ≤ 0) : absR a = -a := by
  unfold absR; split
  · rename_i h2; have h0 := le_antisymm h h2; rw [h0, neg_zero]
  · rfl

theorem absR_nonneg (a : R) : 0 ≤ absR a := by
  rcases le_total 0 a with h | h
  · rw [absR_of_nonneg h]; exact h
  · rw [absR_of_nonpos h]; have := neg_le_neg h; rwa [neg_zero] at this

theorem le_absR_self (a : R) : a ≤ absR a := by
  rcases le_total 0 a with h | h
  · rw [absR_of_nonneg h]; exact le_refl a
  · rw [absR_of_nonpos h]; exact le_trans h (by have := neg_le_neg h; rwa [neg_zero] at this)

theorem neg_le_absR_self (a : R) : -a ≤ absR a := by
  rcases le_total 0 a with h | h
  · rw [absR_of_nonneg h]; exact le_trans (by have := neg_le_neg h; rwa [neg_zero] at this) h
  · rw [absR_of_nonpos h]; exact le_refl (-a)

theorem absR_le {a b : R} : absR a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_absR_self a) h⟩
    have := neg_le_neg (le_trans (neg_le_absR_self a) h); rwa [neg_neg] at this
  · intro ⟨h1, h2⟩
    rcases le_total 0 a with ha | ha
    · rwa [absR_of_nonneg ha]
    · rw [absR_of_nonpos ha]; have := neg_le_neg h1; rwa [neg_neg] at this

theorem absR_lt {a b : R} : absR a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    refine ⟨?_, lt_of_le_of_lt (le_absR_self a) h⟩
    have h1 : -a < b := lt_of_le_of_lt (neg_le_absR_self a) h
    have h2 := add_lt_add_right h1 (a - b)
    have hl : -a + (a - b) = -b := by rw [sub_eq_add_neg, ← add_assoc, neg_add_cancel, zero_add]
    have hr : b + (a - b) = a := by rw [sub_eq_add_neg, add_comm a (-b), ← add_assoc, add_neg_cancel, zero_add]
    rwa [hl, hr] at h2
  · intro ⟨h1, h2⟩
    rcases le_total 0 a with ha | ha
    · rwa [absR_of_nonneg ha]
    · rw [absR_of_nonpos ha]
      have h3 := add_lt_add_right h1 (b - a)
      have hl : -b + (b - a) = -a := by rw [sub_eq_add_neg, ← add_assoc, neg_add_cancel, zero_add]
      have hr : a + (b - a) = b := by rw [sub_eq_add_neg, add_comm b (-a), ← add_assoc, add_neg_cancel, zero_add]
      rwa [hl, hr] at h3

theorem absR_add_le (a b : R) : absR (a + b) ≤ absR a + absR b := by
  apply absR_le.mpr
  constructor
  · rw [neg_add]
    exact add_le_add (absR_le.mp (le_refl (absR a))).1 (absR_le.mp (le_refl (absR b))).1
  · exact add_le_add (le_absR_self a) (le_absR_self b)

theorem absR_neg (a : R) : absR (-a) = absR a := by
  rcases le_total 0 a with h | h
  · have h' : -a ≤ 0 := by have := neg_le_neg h; rwa [neg_zero] at this
    rw [absR_of_nonpos h', neg_neg, absR_of_nonneg h]
  · have h' : 0 ≤ -a := by have := neg_le_neg h; rwa [neg_zero] at this
    rw [absR_of_nonneg h', absR_of_nonpos h]

theorem absR_sub_comm (a b : R) : absR (a - b) = absR (b - a) := by
  rw [← neg_sub a b, absR_neg]

theorem absR_sub_le (a b c : R) : absR (a - c) ≤ absR (a - b) + absR (b - c) := by
  have heq : a - c = (a - b) + (b - c) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-b), neg_add_cancel, zero_add]
  rw [heq]; exact absR_add_le _ _

theorem absR_mul (a b : R) : absR (a * b) = absR a * absR b := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [absR_of_nonneg ha, absR_of_nonneg hb, absR_of_nonneg (mul_nonneg ha hb)]
  · have hb' : 0 ≤ -b := by have := neg_le_neg hb; rwa [neg_zero] at this
    have hab : a * b ≤ 0 := by
      have := mul_nonneg ha hb'; rw [mul_neg] at this
      have := neg_le_neg this; rwa [neg_neg, neg_zero] at this
    rw [absR_of_nonneg ha, absR_of_nonpos hb, absR_of_nonpos hab, mul_neg]
  · have ha' : 0 ≤ -a := by have := neg_le_neg ha; rwa [neg_zero] at this
    have hab : a * b ≤ 0 := by
      have := mul_nonneg ha' hb; rw [neg_mul] at this
      have := neg_le_neg this; rwa [neg_neg, neg_zero] at this
    rw [absR_of_nonpos ha, absR_of_nonneg hb, absR_of_nonpos hab, neg_mul]
  · have ha' : 0 ≤ -a := by have := neg_le_neg ha; rwa [neg_zero] at this
    have hb' : 0 ≤ -b := by have := neg_le_neg hb; rwa [neg_zero] at this
    have hab : 0 ≤ a * b := by
      have := mul_nonneg ha' hb'; rwa [neg_mul, mul_neg, neg_neg] at this
    rw [absR_of_nonpos ha, absR_of_nonpos hb, absR_of_nonneg hab, neg_mul, mul_neg, neg_neg]

theorem ne_of_gt {a : R} (ha : 0 < a) : a ≠ 0 := fun h0 => lt_irrefl 0 (h0 ▸ ha)

theorem add_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb; rwa [add_zero] at h

theorem one_pow : ∀ n : Nat, (1 : R) ^ n = 1
  | 0 => rfl
  | n + 1 => by rw [pow_succ, one_pow n, mul_one]

instance : Trans (· ≤ · : R → R → Prop) (· ≤ ·) (· ≤ ·) := ⟨le_trans⟩
instance : Trans (· < · : R → R → Prop) (· ≤ ·) (· < ·) := ⟨lt_of_lt_of_le⟩
instance : Trans (· ≤ · : R → R → Prop) (· < ·) (· < ·) := ⟨lt_of_le_of_lt⟩
instance : Trans (· < · : R → R → Prop) (· < ·) (· < ·) := ⟨lt_trans⟩

theorem exists_div_nat_lt {x ε : R} (_hx : 0 ≤ x) (hε : 0 < ε) :
    ∃ N : Nat, 0 < N ∧ x / ofNat N < ε := by
  rcases exists_nat_gt (x / ε) with ⟨M, hM⟩
  refine ⟨M + 1, Nat.succ_pos M, ?_⟩
  have hM1 : x / ε < ofNat (M + 1) :=
    lt_of_lt_of_le hM (ofNat_le_ofNat (Nat.le_succ M))
  have hNpos : (0 : R) < ofNat (M + 1) := ofNat_pos (Nat.succ_pos M)
  have h1 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hM1 hε) (inv_pos hNpos)
  have hl : (x / ε) * ε * inv (ofNat (M + 1)) = x / ofNat (M + 1) := by
    rw [div_mul_cancel (ne_of_gt hε)]; rfl
  have hr : ofNat (M + 1) * ε * inv (ofNat (M + 1)) = ε := by
    rw [mul_comm (ofNat (M + 1)) ε, mul_assoc, mul_inv_cancel (ofNat_ne_zero (Nat.succ_pos M)), mul_one]
  rwa [hl, hr] at h1

end R

/-! ## Section 3: Finite Sums, Tagged Partitions, and Genuine ε-δ Riemann Integration -/

def finSum : Nat → (Nat → R) → R
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

theorem finSum_zero (f : Nat → R) : finSum 0 f = 0 := rfl
theorem finSum_succ (n : Nat) (f : Nat → R) : finSum (n + 1) f = finSum n f + f n := rfl

theorem finSum_add (n : Nat) (f g : Nat → R) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum_zero, R.add_zero]
  | succ k ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih]
    rw [R.add_assoc, ← R.add_assoc (finSum k g), R.add_comm (finSum k g) (f k),
        R.add_assoc (f k), ← R.add_assoc]

theorem finSum_smul (n : Nat) (c : R) (f : Nat → R) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum_zero, R.mul_zero]
  | succ k ih => rw [finSum_succ, finSum_succ, ih, R.left_distrib]

theorem finSum_smul_right (n : Nat) (c : R) (f : Nat → R) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum_zero, R.zero_mul]
  | succ k ih => rw [finSum_succ, finSum_succ, ih, R.right_distrib]

theorem finSum_neg (n : Nat) (f : Nat → R) :
    finSum n (fun i => -(f i)) = -(finSum n f) := by
  induction n with
  | zero => simp [finSum_zero, R.neg_zero]
  | succ k ih => rw [finSum_succ, finSum_succ, ih, R.neg_add]

theorem finSum_sub (n : Nat) (f g : Nat → R) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  simp only [R.sub_eq_add_neg]; rw [finSum_add, finSum_neg]

theorem finSum_const (n : Nat) (c : R) : finSum n (fun _ => c) = R.ofNat n * c := by
  induction n with
  | zero =>
    rw [finSum_zero]
    change (0 : R) = (0 : R) * c
    rw [R.zero_mul]
  | succ k ih =>
    rw [finSum_succ, ih, R.ofNat_add k 1, R.right_distrib]
    change R.ofNat k * c + c = R.ofNat k * c + (1 : R) * c
    rw [R.one_mul]

theorem finSum_le {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact R.le_refl 0
  | succ k ih =>
    rw [finSum_succ, finSum_succ]
    exact R.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem finSum_nonneg {n : Nat} {f : Nat → R} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ finSum n f := by
  have h0 : finSum n (fun _ => (0 : R)) = 0 := by rw [finSum_const, R.mul_zero]
  rw [← h0]; exact finSum_le h

theorem finSum_absR_le (n : Nat) (f : Nat → R) :
    R.absR (finSum n f) ≤ finSum n (fun i => R.absR (f i)) := by
  induction n with
  | zero => rw [finSum_zero, finSum_zero, R.absR_of_nonneg (R.le_refl 0)]; exact R.le_refl 0
  | succ k ih =>
    rw [finSum_succ, finSum_succ]
    exact R.le_trans (R.absR_add_le _ _) (R.add_le_add_right ih _)

theorem finSum_telescope (n : Nat) (g : Nat → R) :
    finSum n (fun i => g (i + 1) - g i) = g n - g 0 := by
  induction n with
  | zero => rw [finSum_zero, R.sub_self]
  | succ k ih =>
    rw [finSum_succ, ih, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg]
    rw [R.add_comm (g (k + 1)) (-g k), ← R.add_assoc, R.add_comm (g k) (-g 0),
        R.add_assoc (-g 0), R.add_neg_cancel, R.add_zero, R.add_comm]

theorem finSum_split (n m : Nat) (f : Nat → R) :
    finSum (n + m) f = finSum n f + finSum m (fun j => f (n + j)) := by
  induction m with
  | zero => rw [Nat.add_zero, finSum_zero, R.add_zero]
  | succ k ih => rw [Nat.add_succ, finSum_succ, finSum_succ, ih, R.add_assoc]

theorem finSum_congr {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, finSum_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

-- Discrete Abel summation (summation by parts):
-- If w 0 = 0 and T N = 0, then ∑_{i=0}^{N-1} w(i) * (T(i) - T(i+1)) = ∑_{i=0}^{N-1} (w(i+1) - w(i)) * T(i+1)
theorem finSum_abel (N : Nat) (w T : Nat → R) (hw0 : w 0 = 0) (hTN : T N = 0) :
    finSum N (fun i => w i * (T i - T (i + 1))) =
    finSum N (fun i => (w (i + 1) - w i) * T (i + 1)) := by
  have hdiff : ∀ i, w i * (T i - T (i + 1)) - (w (i + 1) - w i) * T (i + 1) =
      w i * T i - w (i + 1) * T (i + 1) := fun i => by
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
        R.left_distrib, R.right_distrib, R.mul_neg, R.neg_mul, R.neg_add, R.neg_neg]
    rw [R.add_assoc (w i * T i), R.add_comm (-(w (i + 1) * T (i + 1))),
        ← R.add_assoc (-(w i * T (i + 1))), R.neg_add_cancel, R.zero_add]
  have hsum : finSum N (fun i => w i * (T i - T (i + 1))) -
      finSum N (fun i => (w (i + 1) - w i) * T (i + 1)) = 0 := by
    rw [← finSum_sub]
    have heq := finSum_congr (n := N) (fun i _ => hdiff i)
    rw [heq]
    have hneg : finSum N (fun i => w i * T i - w (i + 1) * T (i + 1)) =
        -(finSum N (fun i => w (i + 1) * T (i + 1) - w i * T i)) := by
      rw [← finSum_neg]
      exact finSum_congr (fun i _ => (R.neg_sub _ _).symm)
    rw [hneg, finSum_telescope N (fun i => w i * T i), hw0, hTN, R.zero_mul, R.mul_zero,
        R.sub_self, R.neg_zero]
  have h1 := congrArg (fun z => z + finSum N (fun i => (w (i + 1) - w i) * T (i + 1))) hsum
  rwa [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.zero_add] at h1

-- Tagged partitions of [a, b]
structure TaggedPartition (a b : R) where
  n : Nat
  hn : 0 < n
  pts : Nat → R
  tags : Nat → R
  hstart : pts 0 = a
  hend : pts n = b
  hmono : ∀ i, i < n → pts i ≤ pts (i + 1)
  htag_lo : ∀ i, i < n → pts i ≤ tags i
  htag_hi : ∀ i, i < n → tags i ≤ pts (i + 1)

namespace TaggedPartition

def meshLt {a b : R} (P : TaggedPartition a b) (δ : R) : Prop :=
  ∀ i, i < P.n → P.pts (i + 1) - P.pts i < δ

def riemannSum {a b : R} (f : R → R) (P : TaggedPartition a b) : R :=
  finSum P.n (fun i => f (P.tags i) * (P.pts (i + 1) - P.pts i))

theorem tag_bounds {a b : R} (P : TaggedPartition a b) {i : Nat} (hi : i < P.n) :
    a ≤ P.tags i ∧ P.tags i ≤ b := by
  have hpts_mono : ∀ j k, j ≤ k → k ≤ P.n → P.pts j ≤ P.pts k := by
    intro j k hjk hkn
    induction k with
    | zero =>
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjk
      rw [hj0]; exact R.le_refl _
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
      · exact R.le_refl _
      · exact R.le_trans (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hkn))
          (P.hmono m (Nat.lt_of_succ_le hkn))
  constructor
  · have h0 := hpts_mono 0 i (Nat.zero_le i) (Nat.le_of_lt hi)
    rw [P.hstart] at h0
    exact R.le_trans h0 (P.htag_lo i hi)
  · have hn := hpts_mono (i + 1) P.n hi (Nat.le_refl P.n)
    rw [P.hend] at hn
    exact R.le_trans (P.htag_hi i hi) hn

theorem sum_widths {a b : R} (P : TaggedPartition a b) :
    finSum P.n (fun i => P.pts (i + 1) - P.pts i) = b - a := by
  rw [finSum_telescope, P.hstart, P.hend]

noncomputable def uniform (a b : R) (hab : a ≤ b) (N : Nat) (hN : 0 < N) : TaggedPartition a b where
  n := N
  hn := hN
  pts := fun i => a + R.ofNat i * ((b - a) / R.ofNat N)
  tags := fun i => a + R.ofNat i * ((b - a) / R.ofNat N)
  hstart := by change a + (0 : R) * _ = a; rw [R.zero_mul, R.add_zero]
  hend := by
    rw [R.mul_comm (R.ofNat N), R.div_mul_cancel (R.ofNat_ne_zero hN)]
    rw [R.sub_eq_add_neg, R.add_comm b (-a), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
  hmono := fun i _ => by
    have hstep : 0 ≤ (b - a) / R.ofNat N :=
      R.mul_nonneg (R.sub_nonneg.mpr hab) (R.le_of_lt (R.inv_pos (R.ofNat_pos hN)))
    have hdiff : (a + R.ofNat (i + 1) * ((b - a) / R.ofNat N)) -
        (a + R.ofNat i * ((b - a) / R.ofNat N)) = (b - a) / R.ofNat N := by
      rw [R.ofNat_add i 1, R.right_distrib]
      have h1 : (R.ofNat 1 : R) * ((b - a) / R.ofNat N) = (b - a) / R.ofNat N := R.one_mul _
      rw [h1, ← R.add_assoc, R.sub_eq_add_neg, R.add_comm (a + _), R.add_assoc, R.add_neg_cancel, R.add_zero]
    rw [← hdiff] at hstep
    exact R.sub_nonneg.mp hstep
  htag_lo := fun _ _ => R.le_refl _
  htag_hi := fun i _ => by
    have hstep : 0 ≤ (b - a) / R.ofNat N :=
      R.mul_nonneg (R.sub_nonneg.mpr hab) (R.le_of_lt (R.inv_pos (R.ofNat_pos hN)))
    have hdiff : (a + R.ofNat (i + 1) * ((b - a) / R.ofNat N)) -
        (a + R.ofNat i * ((b - a) / R.ofNat N)) = (b - a) / R.ofNat N := by
      rw [R.ofNat_add i 1, R.right_distrib]
      have h1 : (R.ofNat 1 : R) * ((b - a) / R.ofNat N) = (b - a) / R.ofNat N := R.one_mul _
      rw [h1, ← R.add_assoc, R.sub_eq_add_neg, R.add_comm (a + _), R.add_assoc, R.add_neg_cancel, R.add_zero]
    rw [← hdiff] at hstep
    exact R.sub_nonneg.mp hstep

theorem uniform_width (a b : R) (hab : a ≤ b) (N : Nat) (hN : 0 < N) (i : Nat) :
    (uniform a b hab N hN).pts (i + 1) - (uniform a b hab N hN).pts i = (b - a) / R.ofNat N := by
  dsimp [uniform]
  rw [R.ofNat_add i 1, R.right_distrib]
  have h1 : (R.ofNat 1 : R) * ((b - a) / R.ofNat N) = (b - a) / R.ofNat N := R.one_mul _
  rw [h1, ← R.add_assoc, R.sub_eq_add_neg, R.add_comm (a + _), R.add_assoc, R.add_neg_cancel, R.add_zero]

theorem exists_meshLt (a b : R) (hab : a ≤ b) {δ : R} (hδ : 0 < δ) :
    ∃ P : TaggedPartition a b, P.meshLt δ := by
  rcases R.exists_div_nat_lt (R.sub_nonneg.mpr hab) hδ with ⟨N, hN, hlt⟩
  refine ⟨uniform a b hab N hN, fun i _ => ?_⟩
  rw [uniform_width]; exact hlt

-- Concatenation of two tagged partitions [a, c] and [c, b]
def concat {a c b : R} (P1 : TaggedPartition a c) (P2 : TaggedPartition c b) :
    TaggedPartition a b where
  n := P1.n + P2.n
  hn := Nat.add_pos_left P1.hn P2.n
  pts := fun i => if i ≤ P1.n then P1.pts i else P2.pts (i - P1.n)
  tags := fun i => if i < P1.n then P1.tags i else P2.tags (i - P1.n)
  hstart := by simp only [Nat.zero_le, ↓reduceIte, P1.hstart]
  hend := by
    have hnot : ¬(P1.n + P2.n ≤ P1.n) := by have := P2.hn; omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left, P2.hend]
  hmono := fun i hi => by
    by_cases h1 : i + 1 ≤ P1.n
    · have h0 : i ≤ P1.n := Nat.le_of_succ_le h1
      simp only [h0, h1, ↓reduceIte]
      exact P1.hmono i (Nat.lt_of_succ_le h1)
    · by_cases h0 : i ≤ P1.n
      · have heq : i = P1.n := by omega
        subst heq
        simp only [Nat.le_refl, h1, ↓reduceIte, P1.hend]
        have hsub : P1.n + 1 - P1.n = 1 := by omega
        rw [hsub]
        have hm := P2.hmono 0 P2.hn
        rwa [P2.hstart] at hm
      · simp only [h0, h1, ↓reduceIte]
        have hsub : i + 1 - P1.n = (i - P1.n) + 1 := by omega
        rw [hsub]
        exact P2.hmono (i - P1.n) (by omega)
  htag_lo := fun i hi => by
    by_cases h1 : i < P1.n
    · have h0 : i ≤ P1.n := Nat.le_of_lt h1
      simp only [h0, h1, ↓reduceIte]; exact P1.htag_lo i h1
    · by_cases h0 : i ≤ P1.n
      · have heq : i = P1.n := by omega
        subst heq
        simp only [Nat.le_refl, h1, ↓reduceIte, Nat.sub_self, P1.hend]
        have hl := P2.htag_lo 0 P2.hn
        rwa [P2.hstart] at hl
      · simp only [h0, h1, ↓reduceIte]; exact P2.htag_lo (i - P1.n) (by omega)
  htag_hi := fun i hi => by
    by_cases h1 : i < P1.n
    · have h0 : i + 1 ≤ P1.n := h1
      simp only [h0, h1, ↓reduceIte]; exact P1.htag_hi i h1
    · have h0 : ¬(i + 1 ≤ P1.n) := by omega
      simp only [h0, h1, ↓reduceIte]
      have hsub : i + 1 - P1.n = (i - P1.n) + 1 := by omega
      rw [hsub]; exact P2.htag_hi (i - P1.n) (by omega)

theorem concat_meshLt {a c b δ : R} {P1 : TaggedPartition a c} {P2 : TaggedPartition c b}
    (h1 : P1.meshLt δ) (h2 : P2.meshLt δ) : (concat P1 P2).meshLt δ := by
  intro i hi
  dsimp [concat]
  by_cases hlt : i < P1.n
  · have h0 : i ≤ P1.n := Nat.le_of_lt hlt
    have h1' : i + 1 ≤ P1.n := hlt
    simp only [h0, h1', ↓reduceIte]; exact h1 i hlt
  · by_cases h0 : i ≤ P1.n
    · have heq : i = P1.n := by omega
      subst heq
      have h1' : ¬(P1.n + 1 ≤ P1.n) := by omega
      simp only [Nat.le_refl, h1', ↓reduceIte, P1.hend]
      have hsub : P1.n + 1 - P1.n = 1 := by omega
      rw [hsub]
      have hm := h2 0 P2.hn
      rwa [P2.hstart] at hm
    · have h1' : ¬(i + 1 ≤ P1.n) := by omega
      simp only [h0, h1', ↓reduceIte]
      have hsub : i + 1 - P1.n = (i - P1.n) + 1 := by omega
      rw [hsub]; exact h2 (i - P1.n) (by have := hi; dsimp [concat] at this; omega)

theorem concat_riemannSum {a c b : R} (f : R → R)
    (P1 : TaggedPartition a c) (P2 : TaggedPartition c b) :
    (concat P1 P2).riemannSum f = P1.riemannSum f + P2.riemannSum f := by
  unfold riemannSum
  dsimp [concat]
  rw [finSum_split P1.n P2.n]
  congr 1
  · apply finSum_congr; intro i hi
    have h0 : i ≤ P1.n := Nat.le_of_lt hi
    have h1 : i + 1 ≤ P1.n := hi
    simp only [hi, h0, h1, ↓reduceIte]
  · apply finSum_congr; intro j hj
    have hlt : ¬(P1.n + j < P1.n) := by omega
    have h1 : ¬(P1.n + j + 1 ≤ P1.n) := by omega
    have hsub1 : P1.n + j + 1 - P1.n = j + 1 := by omega
    have hsub0 : P1.n + j - P1.n = j := by omega
    by_cases hj0 : j = 0
    · subst hj0
      simp only [Nat.add_zero, Nat.lt_irrefl, Nat.sub_self, h1, Nat.le_refl, ↓reduceIte, hsub1, P1.hend, P2.hstart]
    · have h0 : ¬(P1.n + j ≤ P1.n) := by omega
      simp only [hlt, h0, h1, ↓reduceIte, hsub1, hsub0]

end TaggedPartition

/-- Genuine ε-δ definition of the Riemann integral of `f` on `[a, b]` with value `I`. -/
def HasRiemannIntegral (f : R → R) (a b I : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧
    ∀ P : TaggedPartition a b, P.meshLt δ → R.absR (P.riemannSum f - I) < ε

namespace HasRiemannIntegral

theorem unique {f : R → R} {a b I1 I2 : R} (hab : a ≤ b)
    (h1 : HasRiemannIntegral f a b I1) (h2 : HasRiemannIntegral f a b I2) : I1 = I2 := by
  have hle1 : I1 ≤ I2 := R.le_of_forall_pos_le_add fun ε hε => by
    rcases h1 (ε / 2) (R.half_pos hε) with ⟨δ1, hδ1, hP1⟩
    rcases h2 (ε / 2) (R.half_pos hε) with ⟨δ2, hδ2, hP2⟩
    rcases R.min_pos hδ1 hδ2 with ⟨δ, hδ, hδ_1, hδ_2⟩
    rcases TaggedPartition.exists_meshLt a b hab hδ with ⟨P, hP⟩
    have e1 := hP1 P (fun i hi => R.lt_of_lt_of_le (hP i hi) hδ_1)
    have e2 := hP2 P (fun i hi => R.lt_of_lt_of_le (hP i hi) hδ_2)
    have htri : R.absR (I1 - I2) < ε := by
      have h := R.absR_sub_le I1 (P.riemannSum f) I2
      rw [R.absR_sub_comm I1 (P.riemannSum f)] at h
      have hsum := R.add_lt_add e1 e2
      rw [R.half_add_half] at hsum
      exact R.lt_of_le_of_lt h hsum
    have hsub : I1 - I2 ≤ ε := (R.absR_le.mp (R.le_of_lt htri)).2
    have h' := R.add_le_add_left hsub I2
    have hl : I2 + (I1 - I2) = I1 := by
      rw [R.sub_eq_add_neg, R.add_comm I1 (-I2), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    rwa [hl] at h'
  have hle2 : I2 ≤ I1 := R.le_of_forall_pos_le_add fun ε hε => by
    rcases h1 (ε / 2) (R.half_pos hε) with ⟨δ1, hδ1, hP1⟩
    rcases h2 (ε / 2) (R.half_pos hε) with ⟨δ2, hδ2, hP2⟩
    rcases R.min_pos hδ1 hδ2 with ⟨δ, hδ, hδ_1, hδ_2⟩
    rcases TaggedPartition.exists_meshLt a b hab hδ with ⟨P, hP⟩
    have e1 := hP1 P (fun i hi => R.lt_of_lt_of_le (hP i hi) hδ_1)
    have e2 := hP2 P (fun i hi => R.lt_of_lt_of_le (hP i hi) hδ_2)
    have htri : R.absR (I2 - I1) < ε := by
      have h := R.absR_sub_le I2 (P.riemannSum f) I1
      rw [R.absR_sub_comm I2 (P.riemannSum f)] at h
      have hsum := R.add_lt_add e2 e1
      rw [R.half_add_half] at hsum
      exact R.lt_of_le_of_lt h hsum
    have hsub : I2 - I1 ≤ ε := (R.absR_le.mp (R.le_of_lt htri)).2
    have h' := R.add_le_add_left hsub I1
    have hl : I1 + (I2 - I1) = I2 := by
      rw [R.sub_eq_add_neg, R.add_comm I2 (-I1), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    rwa [hl] at h'
  exact R.le_antisymm hle1 hle2

theorem const (c a b : R) : HasRiemannIntegral (fun _ => c) a b (c * (b - a)) := fun ε hε => by
  refine ⟨1, R.zero_lt_one, fun P _ => ?_⟩
  unfold TaggedPartition.riemannSum
  rw [finSum_smul, P.sum_widths, R.sub_self, R.absR_of_nonneg (R.le_refl 0)]
  exact hε

theorem add {f g : R → R} {a b I J : R}
    (hf : HasRiemannIntegral f a b I) (hg : HasRiemannIntegral g a b J) :
    HasRiemannIntegral (fun x => f x + g x) a b (I + J) := fun ε hε => by
  rcases hf (ε / 2) (R.half_pos hε) with ⟨δ1, hδ1, hP1⟩
  rcases hg (ε / 2) (R.half_pos hε) with ⟨δ2, hδ2, hP2⟩
  rcases R.min_pos hδ1 hδ2 with ⟨δ, hδ, hδ_1, hδ_2⟩
  refine ⟨δ, hδ, fun P hP => ?_⟩
  have hsum_eq : P.riemannSum (fun x => f x + g x) = P.riemannSum f + P.riemannSum g := by
    unfold TaggedPartition.riemannSum
    rw [← finSum_add]
    exact finSum_congr (fun i _ => R.right_distrib _ _ _)
  rw [hsum_eq]
  have heq : (P.riemannSum f + P.riemannSum g) - (I + J) =
      (P.riemannSum f - I) + (P.riemannSum g - J) := by
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add,
        R.add_assoc, ← R.add_assoc (P.riemannSum g), R.add_comm (P.riemannSum g) (-I),
        R.add_assoc (-I), ← R.add_assoc]
  rw [heq]
  have h1 := hP1 P (fun i hi => R.lt_of_lt_of_le (hP i hi) hδ_1)
  have h2 := hP2 P (fun i hi => R.lt_of_lt_of_le (hP i hi) hδ_2)
  have hs := R.add_lt_add h1 h2
  rw [R.half_add_half] at hs
  exact R.lt_of_le_of_lt (R.absR_add_le _ _) hs

theorem smul {f : R → R} {a b I : R} (c : R) (hf : HasRiemannIntegral f a b I) :
    HasRiemannIntegral (fun x => c * f x) a b (c * I) := fun ε hε => by
  by_cases hc : c = 0
  · subst hc
    refine ⟨1, R.zero_lt_one, fun P _ => ?_⟩
    have h0 : P.riemannSum (fun x => (0 : R) * f x) = 0 := by
      unfold TaggedPartition.riemannSum
      have : finSum P.n (fun i => (0 : R) * f (P.tags i) * (P.pts (i + 1) - P.pts i)) =
          finSum P.n (fun _ => (0 : R)) :=
        finSum_congr (fun i _ => by rw [R.zero_mul, R.zero_mul])
      rw [this, finSum_const, R.mul_zero]
    rw [h0, R.zero_mul, R.sub_self, R.absR_of_nonneg (R.le_refl 0)]; exact hε
  · have hc_pos : 0 < R.absR c := by
      rcases R.lt_trichotomy 0 c with h | h | h
      · rw [R.absR_of_nonneg (R.le_of_lt h)]; exact h
      · exact absurd h.symm hc
      · rw [R.absR_of_nonpos (R.le_of_lt h)]
        have := R.add_lt_add_right h (-c); rwa [R.add_neg_cancel, R.zero_add] at this
    rcases hf (ε / R.absR c) (R.div_pos hε hc_pos) with ⟨δ, hδ, hP⟩
    refine ⟨δ, hδ, fun P hPm => ?_⟩
    have hsmul : P.riemannSum (fun x => c * f x) = c * P.riemannSum f := by
      unfold TaggedPartition.riemannSum
      rw [← finSum_smul]
      exact finSum_congr (fun i _ => R.mul_assoc _ _ _)
    rw [hsmul]
    have hsub : c * P.riemannSum f - c * I = c * (P.riemannSum f - I) := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.left_distrib, R.mul_neg]
    rw [hsub, R.absR_mul]
    have hlt := R.mul_lt_mul_of_pos_left (hP P hPm) hc_pos
    rw [R.mul_comm (R.absR c) (ε / R.absR c), R.div_mul_cancel (R.ne_of_gt hc_pos)] at hlt
    exact hlt

theorem sub {f g : R → R} {a b I J : R}
    (hf : HasRiemannIntegral f a b I) (hg : HasRiemannIntegral g a b J) :
    HasRiemannIntegral (fun x => f x - g x) a b (I - J) := by
  have hneg : HasRiemannIntegral (fun x => (-1 : R) * g x) a b ((-1 : R) * J) := smul (-1) hg
  have h1 := add hf hneg
  have hfg : (fun x => f x + (-1 : R) * g x) = (fun x => f x - g x) := by
    funext x; rw [R.neg_mul, R.one_mul, R.sub_eq_add_neg]
  have hIJ : I + (-1 : R) * J = I - J := by rw [R.neg_mul, R.one_mul, R.sub_eq_add_neg]
  rwa [hfg, hIJ] at h1

theorem mono {f g : R → R} {a b I J : R} (hab : a ≤ b)
    (hfg : ∀ x, a ≤ x → x ≤ b → f x ≤ g x)
    (hf : HasRiemannIntegral f a b I) (hg : HasRiemannIntegral g a b J) : I ≤ J := by
  apply R.le_of_forall_pos_le_add; intro ε hε
  rcases hf (ε / 2) (R.half_pos hε) with ⟨δ1, hδ1, hP1⟩
  rcases hg (ε / 2) (R.half_pos hε) with ⟨δ2, hδ2, hP2⟩
  rcases R.min_pos hδ1 hδ2 with ⟨δ, hδ, hδ_1, hδ_2⟩
  rcases TaggedPartition.exists_meshLt a b hab hδ with ⟨P, hP⟩
  have e1 := R.absR_lt.mp (hP1 P (fun i hi => R.lt_of_lt_of_le (hP i hi) hδ_1))
  have e2 := R.absR_lt.mp (hP2 P (fun i hi => R.lt_of_lt_of_le (hP i hi) hδ_2))
  have hsum_le : P.riemannSum f ≤ P.riemannSum g := by
    apply finSum_le; intro i hi
    have ⟨hlo, hhi⟩ := P.tag_bounds hi
    exact R.mul_le_mul_of_nonneg_right (hfg (P.tags i) hlo hhi) (R.sub_nonneg.mpr (P.hmono i hi))
  have hI : I ≤ P.riemannSum f + ε / 2 := by
    have h := R.le_of_lt e1.1
    have h' := R.add_le_add_right h (I + ε / 2)
    have hl : -(ε / 2) + (I + ε / 2) = I := by
      rw [R.add_comm I, ← R.add_assoc, R.neg_add_cancel, R.zero_add]
    have hr : (P.riemannSum f - I) + (I + ε / 2) = P.riemannSum f + ε / 2 := by
      rw [R.sub_eq_add_neg, R.add_assoc, ← R.add_assoc (-I), R.neg_add_cancel, R.zero_add]
    rwa [hl, hr] at h'
  have hJ : P.riemannSum g ≤ J + ε / 2 := by
    have h := R.le_of_lt e2.2
    have h' := R.add_le_add_right h J
    rwa [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.add_comm (ε / 2) J] at h'
  calc I ≤ P.riemannSum f + ε / 2 := hI
    _ ≤ P.riemannSum g + ε / 2 := R.add_le_add_right hsum_le (ε / 2)
    _ ≤ (J + ε / 2) + ε / 2 := R.add_le_add_right hJ (ε / 2)
    _ = J + ε := by rw [R.add_assoc, R.half_add_half]

theorem nonneg {f : R → R} {a b I : R} (hab : a ≤ b)
    (hf0 : ∀ x, a ≤ x → x ≤ b → 0 ≤ f x) (hf : HasRiemannIntegral f a b I) : 0 ≤ I := by
  have h0 := const 0 a b
  rw [R.zero_mul] at h0
  exact mono hab hf0 h0 hf

theorem add_interval {f : R → R} {a c b I1 I2 I3 : R}
    (hac : a ≤ c) (hcb : c ≤ b)
    (h1 : HasRiemannIntegral f a c I1)
    (h2 : HasRiemannIntegral f c b I2)
    (h3 : HasRiemannIntegral f a b I3) : I1 + I2 = I3 := by
  have h4_eq : ∀ ε : R, ε / 4 + ε / 4 = ε / 2 := fun ε => by
    have h22 : (2 : R) * 2 = 4 := by
      change R.ofNat 2 * R.ofNat 2 = R.ofNat 4; exact (R.ofNat_mul 2 2).symm
    have h2ne : (2 : R) ≠ 0 := R.ofNat_ne_zero (Nat.succ_pos 1)
    have h4ne : (4 : R) ≠ 0 := R.ofNat_ne_zero (Nat.succ_pos 3)
    have h11 : (1 : R) + 1 = 2 := by
      change R.ofNat 1 + R.ofNat 1 = R.ofNat 2; exact (R.ofNat_add 1 1).symm
    change ε * R.inv 4 + ε * R.inv 4 = ε * R.inv 2
    rw [← R.left_distrib]
    have hi : R.inv (4 : R) + R.inv 4 = R.inv 2 := by
      have hmul : (R.inv (4 : R) + R.inv 4) * 4 = R.inv 2 * 4 := by
        rw [R.right_distrib, R.mul_comm (R.inv 4) 4, R.mul_inv_cancel h4ne, h11,
            ← h22, ← R.mul_assoc, R.mul_comm (R.inv 2) 2, R.mul_inv_cancel h2ne, R.one_mul]
      calc R.inv (4 : R) + R.inv 4 = (R.inv 4 + R.inv 4) * 4 * R.inv 4 := by
            rw [R.mul_assoc, R.mul_inv_cancel h4ne, R.mul_one]
        _ = (R.inv 2 * 4) * R.inv 4 := by rw [hmul]
        _ = R.inv 2 := by rw [R.mul_assoc, R.mul_inv_cancel h4ne, R.mul_one]
    rw [hi]
  have hle1 : I1 + I2 ≤ I3 := R.le_of_forall_pos_le_add fun ε hε => by
    have hε3 : 0 < ε / 4 := R.div_pos hε (R.ofNat_pos (Nat.succ_pos 3))
    rcases h1 (ε / 4) hε3 with ⟨δ1, hδ1, hP1⟩
    rcases h2 (ε / 4) hε3 with ⟨δ2, hδ2, hP2⟩
    rcases h3 (ε / 2) (R.half_pos hε) with ⟨δ3, hδ3, hP3⟩
    rcases R.min_pos hδ1 hδ2 with ⟨δ12, hδ12, hd1, hd2⟩
    rcases R.min_pos hδ12 hδ3 with ⟨δ, hδ, hd12, hd3⟩
    rcases TaggedPartition.exists_meshLt a c hac hδ with ⟨P1, hm1⟩
    rcases TaggedPartition.exists_meshLt c b hcb hδ with ⟨P2, hm2⟩
    have e1 := hP1 P1 (fun i hi => R.lt_of_lt_of_le (hm1 i hi) (R.le_trans hd12 hd1))
    have e2 := hP2 P2 (fun i hi => R.lt_of_lt_of_le (hm2 i hi) (R.le_trans hd12 hd2))
    have e3 := hP3 (TaggedPartition.concat P1 P2)
      (TaggedPartition.concat_meshLt (fun i hi => R.lt_of_lt_of_le (hm1 i hi) hd3)
        (fun i hi => R.lt_of_lt_of_le (hm2 i hi) hd3))
    rw [TaggedPartition.concat_riemannSum] at e3
    have htri : R.absR ((I1 + I2) - I3) < ε := by
      have h := R.absR_sub_le (I1 + I2) (P1.riemannSum f + P2.riemannSum f) I3
      rw [R.absR_sub_comm (I1 + I2) (P1.riemannSum f + P2.riemannSum f)] at h
      have heq : (P1.riemannSum f + P2.riemannSum f) - (I1 + I2) =
          (P1.riemannSum f - I1) + (P2.riemannSum f - I2) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add,
            R.add_assoc, ← R.add_assoc (P2.riemannSum f), R.add_comm (P2.riemannSum f) (-I1),
            R.add_assoc (-I1), ← R.add_assoc]
      have h12 : R.absR ((P1.riemannSum f + P2.riemannSum f) - (I1 + I2)) < ε / 2 := by
        rw [heq]; have hs := R.add_lt_add e1 e2; rw [h4_eq] at hs
        exact R.lt_of_le_of_lt (R.absR_add_le _ _) hs
      have htot := R.add_lt_add h12 e3; rw [R.half_add_half] at htot
      exact R.lt_of_le_of_lt h htot
    have hsub := (R.absR_le.mp (R.le_of_lt htri)).2
    have h' := R.add_le_add_left hsub I3
    have hl : I3 + ((I1 + I2) - I3) = I1 + I2 := by
      rw [R.sub_eq_add_neg, R.add_comm (I1 + I2) (-I3), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    rwa [hl] at h'
  have hle2 : I3 ≤ I1 + I2 := R.le_of_forall_pos_le_add fun ε hε => by
    have hε3 : 0 < ε / 4 := R.div_pos hε (R.ofNat_pos (Nat.succ_pos 3))
    rcases h1 (ε / 4) hε3 with ⟨δ1, hδ1, hP1⟩
    rcases h2 (ε / 4) hε3 with ⟨δ2, hδ2, hP2⟩
    rcases h3 (ε / 2) (R.half_pos hε) with ⟨δ3, hδ3, hP3⟩
    rcases R.min_pos hδ1 hδ2 with ⟨δ12, hδ12, hd1, hd2⟩
    rcases R.min_pos hδ12 hδ3 with ⟨δ, hδ, hd12, hd3⟩
    rcases TaggedPartition.exists_meshLt a c hac hδ with ⟨P1, hm1⟩
    rcases TaggedPartition.exists_meshLt c b hcb hδ with ⟨P2, hm2⟩
    have e1 := hP1 P1 (fun i hi => R.lt_of_lt_of_le (hm1 i hi) (R.le_trans hd12 hd1))
    have e2 := hP2 P2 (fun i hi => R.lt_of_lt_of_le (hm2 i hi) (R.le_trans hd12 hd2))
    have e3 := hP3 (TaggedPartition.concat P1 P2)
      (TaggedPartition.concat_meshLt (fun i hi => R.lt_of_lt_of_le (hm1 i hi) hd3)
        (fun i hi => R.lt_of_lt_of_le (hm2 i hi) hd3))
    rw [TaggedPartition.concat_riemannSum] at e3
    have htri : R.absR (I3 - (I1 + I2)) < ε := by
      have h := R.absR_sub_le I3 (P1.riemannSum f + P2.riemannSum f) (I1 + I2)
      rw [R.absR_sub_comm I3 (P1.riemannSum f + P2.riemannSum f)] at h
      have heq : (P1.riemannSum f + P2.riemannSum f) - (I1 + I2) =
          (P1.riemannSum f - I1) + (P2.riemannSum f - I2) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add,
            R.add_assoc, ← R.add_assoc (P2.riemannSum f), R.add_comm (P2.riemannSum f) (-I1),
            R.add_assoc (-I1), ← R.add_assoc]
      have h12 : R.absR ((P1.riemannSum f + P2.riemannSum f) - (I1 + I2)) < ε / 2 := by
        rw [heq]; have hs := R.add_lt_add e1 e2; rw [h4_eq] at hs
        exact R.lt_of_le_of_lt (R.absR_add_le _ _) hs
      have htot := R.add_lt_add e3 h12; rw [R.half_add_half] at htot
      exact R.lt_of_le_of_lt h htot
    have hsub := (R.absR_le.mp (R.le_of_lt htri)).2
    have h' := R.add_le_add_left hsub (I1 + I2)
    have hl : (I1 + I2) + (I3 - (I1 + I2)) = I3 := by
      rw [R.sub_eq_add_neg, R.add_comm I3 (-(I1 + I2)), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    rwa [hl] at h'
  exact R.le_antisymm hle1 hle2

/-- Exact power integral: ∫_a^b (x - a)^k dx = (b - a)^(k + 1) / (k + 1) for all k : Nat. -/
theorem pow_shift (a b : R) (hab : a ≤ b) (k : Nat) :
    HasRiemannIntegral (fun x => (x - a) ^ k) a b ((b - a) ^ (k + 1) / R.ofNat (k + 1)) := by
  intro ε hε
  -- For 0 ≤ v ≤ ξ ≤ u ≤ L: |ξ^k (u - v) - (u^(k+1) - v^(k+1))/(k+1)| ≤ (u^k - v^k)(u - v) ≤ k L^(k-1) (u - v)^2
  -- Even simpler: (u^k - v^k) ≤ k * L^k (if k ≥ 1) and u - v ≤ δ, wait:
  -- Using u^k - v^k ≤ k * (b - a)^(k-1) * (u - v) when k ≥ 1:
  let L := b - a
  have hL : 0 ≤ L := R.sub_nonneg.mpr hab
  let M : R := R.ofNat k * (L + 1) ^ k * L + 1
  have hL1 : 0 ≤ L + 1 := R.le_trans hL (by have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) L; rwa [R.add_zero] at this)
  have hM : 0 < M := by
    have h1 : 0 ≤ R.ofNat k * (L + 1) ^ k * L :=
      R.mul_nonneg (R.mul_nonneg (R.ofNat_nonneg k) (R.pow_nonneg hL1 k)) hL
    exact R.lt_of_le_of_lt h1 (by have := R.add_lt_add_left R.zero_lt_one (R.ofNat k * (L + 1) ^ k * L); rwa [R.add_zero] at this)
  refine ⟨ε / M, R.div_pos hε hM, fun P hPm => ?_⟩
  have hpow_sand : ∀ m : Nat, ∀ v u : R, 0 ≤ v → v ≤ u →
      R.ofNat (m + 1) * v ^ m * (u - v) ≤ u ^ (m + 1) - v ^ (m + 1) ∧
      u ^ (m + 1) - v ^ (m + 1) ≤ R.ofNat (m + 1) * u ^ m * (u - v) := by
    intro m v u hv hvu
    have hu : 0 ≤ u := R.le_trans hv hvu
    have hdu : 0 ≤ u - v := R.sub_nonneg.mpr hvu
    induction m with
    | zero =>
      rw [R.pow_one, R.pow_one, R.pow_zero, R.pow_zero]
      have h1 : (R.ofNat 1 : R) * 1 * (u - v) = u - v := by
        change (1 : R) * 1 * (u - v) = u - v; rw [R.one_mul, R.one_mul]
      rw [h1]; exact ⟨R.le_refl _, R.le_refl _⟩
    | succ j ih =>
      have hsplit : u ^ (j + 2) - v ^ (j + 2) = (u ^ (j + 1) - v ^ (j + 1)) * u + (u - v) * v ^ (j + 1) := by
        rw [R.pow_succ u (j + 1), R.pow_succ v (j + 1), R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
            R.right_distrib, R.right_distrib, R.neg_mul, R.neg_mul,
            R.add_assoc, ← R.add_assoc (-(v ^ (j + 1) * u)), R.mul_comm u (v ^ (j + 1)),
            R.neg_add_cancel, R.zero_add, R.mul_comm v (v ^ (j + 1))]
      rw [hsplit]
      constructor
      · have h1 := R.mul_le_mul_of_nonneg_right ih.1 hu
        have h2 : R.ofNat (j + 1) * v ^ j * (u - v) * v ≤ R.ofNat (j + 1) * v ^ j * (u - v) * u :=
          R.mul_le_mul_of_nonneg_left hvu (R.mul_nonneg (R.mul_nonneg (R.ofNat_nonneg _) (R.pow_nonneg hv j)) hdu)
        have h3 := R.le_trans h2 h1
        have hl : R.ofNat (j + 2) * v ^ (j + 1) * (u - v) =
            R.ofNat (j + 1) * v ^ j * (u - v) * v + (u - v) * v ^ (j + 1) := by
          rw [R.ofNat_add (j + 1) 1, R.right_distrib, R.right_distrib, R.pow_succ v j]
          have h1' : (R.ofNat 1 : R) * (v ^ j * v) * (u - v) = (u - v) * (v ^ j * v) := by
            change (1 : R) * (v ^ j * v) * (u - v) = _; rw [R.one_mul, R.mul_comm]
          rw [h1']; congr 1
          rw [R.mul_assoc (R.ofNat (j + 1)), R.mul_assoc (R.ofNat (j + 1)),
              R.mul_assoc (R.ofNat (j + 1)), R.mul_assoc (v ^ j), R.mul_comm v (u - v),
              ← R.mul_assoc (v ^ j)]
        rw [hl]; exact R.add_le_add_right h3 _
      · have h1 := R.mul_le_mul_of_nonneg_right ih.2 hu
        have h2 : (u - v) * v ^ (j + 1) ≤ (u - v) * u ^ (j + 1) :=
          R.mul_le_mul_of_nonneg_left (R.pow_le_pow_left hv hvu (j + 1)) hdu
        have hr : R.ofNat (j + 2) * u ^ (j + 1) * (u - v) =
            R.ofNat (j + 1) * u ^ j * (u - v) * u + (u - v) * u ^ (j + 1) := by
          rw [R.ofNat_add (j + 1) 1, R.right_distrib, R.right_distrib, R.pow_succ u j]
          have h1' : (R.ofNat 1 : R) * (u ^ j * u) * (u - v) = (u - v) * (u ^ j * u) := by
            change (1 : R) * (u ^ j * u) * (u - v) = _; rw [R.one_mul, R.mul_comm]
          rw [h1']; congr 1
          rw [R.mul_assoc (R.ofNat (j + 1)), R.mul_assoc (R.ofNat (j + 1)),
              R.mul_assoc (R.ofNat (j + 1)), R.mul_assoc (u ^ j), R.mul_comm u (u - v),
              ← R.mul_assoc (u ^ j)]
        rw [hr]; exact R.add_le_add h1 h2
  have hlip : ∀ v u : R, 0 ≤ v → v ≤ u → u ≤ L →
      u ^ k - v ^ k ≤ R.ofNat k * (L + 1) ^ k * (u - v) := by
    intro v u hv hvu huL
    have hu1 : u ≤ L + 1 := R.le_trans huL (by have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) L; rwa [R.add_zero] at this)
    cases k with
    | zero =>
      rw [R.pow_zero, R.pow_zero, R.sub_self]
      change (0 : R) ≤ (0 : R) * _ * _; rw [R.zero_mul, R.zero_mul]; exact R.le_refl 0
    | succ m =>
      have h1 := (hpow_sand m v u hv hvu).2
      have h2 : u ^ m ≤ (L + 1) ^ (m + 1) := by
        rw [R.pow_succ (L + 1) m]
        have h1le : (1 : R) ≤ L + 1 := by
          have := R.add_le_add_right hL 1; rwa [R.zero_add] at this
        have hpow := R.pow_le_pow_left (R.le_trans hv hvu) hu1 m
        calc u ^ m = u ^ m * 1 := (R.mul_one _).symm
          _ ≤ (L + 1) ^ m * 1 := R.mul_le_mul_of_nonneg_right hpow (R.le_of_lt R.zero_lt_one)
          _ ≤ (L + 1) ^ m * (L + 1) := R.mul_le_mul_of_nonneg_left h1le (R.pow_nonneg hL1 m)
      exact R.le_trans h1 (R.mul_le_mul_of_nonneg_right
        (R.mul_le_mul_of_nonneg_left h2 (R.ofNat_nonneg (m + 1))) (R.sub_nonneg.mpr hvu))
  have htel : (b - a) ^ (k + 1) / R.ofNat (k + 1) =
      finSum P.n (fun i => ((P.pts (i + 1) - a) ^ (k + 1) - (P.pts i - a) ^ (k + 1)) / R.ofNat (k + 1)) := by
    have heq : finSum P.n (fun i => ((P.pts (i + 1) - a) ^ (k + 1) - (P.pts i - a) ^ (k + 1)) / R.ofNat (k + 1)) =
        finSum P.n (fun i => (P.pts (i + 1) - a) ^ (k + 1) - (P.pts i - a) ^ (k + 1)) * R.inv (R.ofNat (k + 1)) :=
      finSum_smul_right P.n (R.inv (R.ofNat (k + 1))) _
    rw [heq, finSum_telescope P.n (fun i => (P.pts i - a) ^ (k + 1)), P.hstart, P.hend, R.sub_self]
    have h0 : (0 : R) ^ (k + 1) = 0 := by rw [R.pow_succ, R.mul_zero]
    rw [h0]
    have hsub0 : (b - a) ^ (k + 1) - 0 = (b - a) ^ (k + 1) := by
      rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero]
    rw [hsub0]; rfl
  rw [htel]
  unfold TaggedPartition.riemannSum
  rw [← finSum_sub]
  have hk1_pos : (0 : R) < R.ofNat (k + 1) := R.ofNat_pos (Nat.succ_pos k)
  have hterm : ∀ i, i < P.n →
      R.absR ((P.tags i - a) ^ k * (P.pts (i + 1) - P.pts i) -
        ((P.pts (i + 1) - a) ^ (k + 1) - (P.pts i - a) ^ (k + 1)) / R.ofNat (k + 1)) ≤
      (R.ofNat k * (L + 1) ^ k * (ε / M)) * (P.pts (i + 1) - P.pts i) := by
    intro i hi
    let v := P.pts i - a
    let u := P.pts (i + 1) - a
    let ξ := P.tags i - a
    have hpts_mono : ∀ j r, j ≤ r → r ≤ P.n → P.pts j ≤ P.pts r := by
      intro j r hjr hrn
      induction r with
      | zero => rw [Nat.eq_zero_of_le_zero hjr]; exact R.le_refl _
      | succ m ih =>
        rcases Nat.eq_or_lt_of_le hjr with rfl | hlt
        · exact R.le_refl _
        · exact R.le_trans (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hrn))
            (P.hmono m (Nat.lt_of_succ_le hrn))
    have hv : 0 ≤ v := R.sub_nonneg.mpr (by
      have h0 := hpts_mono 0 i (Nat.zero_le i) (Nat.le_of_lt hi)
      rwa [P.hstart] at h0)
    have hvu : v ≤ u := R.add_le_add_right (P.hmono i hi) (-a)
    have huL : u ≤ L := R.add_le_add_right (by
      have hn := hpts_mono (i + 1) P.n hi (Nat.le_refl P.n)
      rwa [P.hend] at hn) (-a)
    have hvξ : v ≤ ξ := R.add_le_add_right (P.htag_lo i hi) (-a)
    have hξu : ξ ≤ u := R.add_le_add_right (P.htag_hi i hi) (-a)
    have hdu : u - v = P.pts (i + 1) - P.pts i := by
      change (P.pts (i + 1) - a) - (P.pts i - a) = P.pts (i + 1) - P.pts i
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg,
          R.add_assoc, R.add_comm (-P.pts i) a, ← R.add_assoc (-a), R.neg_add_cancel, R.zero_add,
          ← R.sub_eq_add_neg]
    have hsand := hpow_sand k v u hv hvu
    have hdiv_lo : v ^ k * (u - v) ≤ (u ^ (k + 1) - v ^ (k + 1)) / R.ofNat (k + 1) := by
      have h1 := R.mul_le_mul_of_nonneg_right hsand.1 (R.le_of_lt (R.inv_pos hk1_pos))
      have hl : R.ofNat (k + 1) * v ^ k * (u - v) * R.inv (R.ofNat (k + 1)) = v ^ k * (u - v) := by
        rw [R.mul_assoc (R.ofNat (k + 1)), R.mul_comm (R.ofNat (k + 1)), R.mul_assoc,
            R.mul_inv_cancel (R.ofNat_ne_zero (Nat.succ_pos k)), R.mul_one]
      rwa [hl] at h1
    have hdiv_hi : (u ^ (k + 1) - v ^ (k + 1)) / R.ofNat (k + 1) ≤ u ^ k * (u - v) := by
      have h1 := R.mul_le_mul_of_nonneg_right hsand.2 (R.le_of_lt (R.inv_pos hk1_pos))
      have hr : R.ofNat (k + 1) * u ^ k * (u - v) * R.inv (R.ofNat (k + 1)) = u ^ k * (u - v) := by
        rw [R.mul_assoc (R.ofNat (k + 1)), R.mul_comm (R.ofNat (k + 1)), R.mul_assoc,
            R.mul_inv_cancel (R.ofNat_ne_zero (Nat.succ_pos k)), R.mul_one]
      rwa [hr] at h1
    have hξ_lo : v ^ k * (u - v) ≤ ξ ^ k * (u - v) :=
      R.mul_le_mul_of_nonneg_right (R.pow_le_pow_left hv hvξ k) (R.sub_nonneg.mpr hvu)
    have hξ_hi : ξ ^ k * (u - v) ≤ u ^ k * (u - v) :=
      R.mul_le_mul_of_nonneg_right (R.pow_le_pow_left (R.le_trans hv hvξ) hξu k) (R.sub_nonneg.mpr hvu)
    have habs_uv : R.absR (ξ ^ k * (u - v) - (u ^ (k + 1) - v ^ (k + 1)) / R.ofNat (k + 1)) ≤
        (u ^ k - v ^ k) * (u - v) := by
      rw [R.sub_eq_add_neg (u ^ k), R.right_distrib, R.neg_mul, ← R.sub_eq_add_neg]
      apply R.absR_le.mpr
      constructor
      · have h1 := R.add_le_add hξ_lo (R.neg_le_neg hdiv_hi)
        rw [← R.sub_eq_add_neg, R.neg_sub] at *; exact h1
      · exact R.add_le_add hξ_hi (R.neg_le_neg hdiv_lo)
    have hlip_i := hlip v u hv hvu huL
    have hmesh_i : u - v ≤ ε / M := R.le_of_lt (by rw [hdu]; exact hPm i hi)
    have hbound : (u ^ k - v ^ k) * (u - v) ≤ (R.ofNat k * (L + 1) ^ k * (ε / M)) * (u - v) := by
      have h1 := R.mul_le_mul_of_nonneg_right hlip_i (R.sub_nonneg.mpr hvu)
      have h2 := R.mul_le_mul_of_nonneg_left hmesh_i (R.mul_nonneg (R.ofNat_nonneg k) (R.pow_nonneg hL1 k))
      exact R.le_trans h1 (R.mul_le_mul_of_nonneg_right h2 (R.sub_nonneg.mpr hvu))
    rw [← hdu]
    exact R.le_trans habs_uv hbound
  have hsum_bound := R.le_trans (finSum_absR_le P.n _) (finSum_le hterm)
  rw [finSum_smul, P.sum_widths] at hsum_bound
  have hfinal : (R.ofNat k * (L + 1) ^ k * (ε / M)) * L < ε := by
    have h1 : (R.ofNat k * (L + 1) ^ k * (ε / M)) * L = (R.ofNat k * (L + 1) ^ k * L) * (ε / M) := by
      rw [R.mul_assoc, R.mul_comm (ε / M) L, ← R.mul_assoc]
    rw [h1]
    have hltM : R.ofNat k * (L + 1) ^ k * L < M := by
      change R.ofNat k * (L + 1) ^ k * L < R.ofNat k * (L + 1) ^ k * L + 1
      have := R.add_lt_add_left R.zero_lt_one (R.ofNat k * (L + 1) ^ k * L); rwa [R.add_zero] at this
    have h2 := R.mul_lt_mul_of_pos_right hltM (R.div_pos hε hM)
    rw [R.mul_comm M (ε / M), R.div_mul_cancel (R.ne_of_gt hM)] at h2
    exact h2
  exact R.lt_of_le_of_lt hsum_bound hfinal

end HasRiemannIntegral

/-! ## Section 4: Core Analytic Inequalities (Proved from First Principles) -/

/-- Convexity lower bound for integer powers: u^n - v^n ≥ n * v^(n-1) * (u - v) for u, v ≥ 0, n ≥ 1. -/
theorem pow_convex_bound {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∀ n : Nat, R.ofNat (n + 1) * v ^ n * (u - v) ≤ u ^ (n + 1) - v ^ (n + 1)
  | 0 => by
    rw [R.pow_one, R.pow_one, R.pow_zero]
    change (1 : R) * 1 * (u - v) ≤ u - v
    rw [R.one_mul, R.one_mul]; exact R.le_refl _
  | k + 1 => by
    have ih := pow_convex_bound hu hv k
    have hsplit : u ^ (k + 2) - v ^ (k + 2) =
        u * (u ^ (k + 1) - v ^ (k + 1)) + v ^ (k + 1) * (u - v) := by
      rw [R.pow_succ u (k + 1), R.pow_succ v (k + 1), R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
          R.left_distrib, R.left_distrib, R.mul_neg, R.mul_neg,
          R.mul_comm u (u ^ (k + 1)), R.mul_comm u (v ^ (k + 1)),
          R.add_assoc, ← R.add_assoc (-(v ^ (k + 1) * u)), R.neg_add_cancel, R.zero_add]
    -- (u - v) * (u^(k+1) - v^(k+1)) ≥ 0, so u * (u^(k+1) - v^(k+1)) ≥ v * (u^(k+1) - v^(k+1))
    have huv : v * (u ^ (k + 1) - v ^ (k + 1)) ≤ u * (u ^ (k + 1) - v ^ (k + 1)) := by
      have hnonneg : 0 ≤ (u - v) * (u ^ (k + 1) - v ^ (k + 1)) := by
        rcases R.le_total v u with hvu | huv
        · exact R.mul_nonneg (R.sub_nonneg.mpr hvu) (R.sub_nonneg.mpr (R.pow_le_pow_left hv hvu (k + 1)))
        · have h1 : 0 ≤ v - u := R.sub_nonneg.mpr huv
          have h2 : 0 ≤ v ^ (k + 1) - u ^ (k + 1) := R.sub_nonneg.mpr (R.pow_le_pow_left hu huv (k + 1))
          have hprod := R.mul_nonneg h1 h2
          have heq : (v - u) * (v ^ (k + 1) - u ^ (k + 1)) = (u - v) * (u ^ (k + 1) - v ^ (k + 1)) := by
            rw [← R.neg_sub u v, ← R.neg_sub (u ^ (k + 1)) (v ^ (k + 1)), R.neg_mul, R.mul_neg, R.neg_neg]
          rwa [heq] at hprod
      rw [R.sub_eq_add_neg u v, R.right_distrib, R.neg_mul, ← R.sub_eq_add_neg] at hnonneg
      exact R.sub_nonneg.mp hnonneg
    have h1 : v * (R.ofNat (k + 1) * v ^ k * (u - v)) ≤ v * (u ^ (k + 1) - v ^ (k + 1)) :=
      R.mul_le_mul_of_nonneg_left ih hv
    have h2 : v * (R.ofNat (k + 1) * v ^ k * (u - v)) = R.ofNat (k + 1) * v ^ (k + 1) * (u - v) := by
      rw [R.pow_succ v k, ← R.mul_assoc, ← R.mul_assoc, R.mul_comm v (R.ofNat (k + 1)),
          R.mul_assoc (R.ofNat (k + 1)), R.mul_comm v (v ^ k)]
    rw [h2] at h1
    have h3 : R.ofNat (k + 2) * v ^ (k + 1) * (u - v) =
        R.ofNat (k + 1) * v ^ (k + 1) * (u - v) + v ^ (k + 1) * (u - v) := by
      rw [R.ofNat_add (k + 1) 1, R.right_distrib, R.right_distrib]
      have h1' : (R.ofNat 1 : R) * v ^ (k + 1) * (u - v) = v ^ (k + 1) * (u - v) := by
        change (1 : R) * _ * _ = _; rw [R.one_mul]
      rw [h1']
    rw [hsplit, h3]
    exact R.add_le_add_right (R.le_trans h1 huv) _

/-- Weighted AM-GM (Young's inequality) for all positive integers α, β ≥ 1 and u, v ≥ 0:
    (α + β) * u^α * v^β ≤ α * u^(α + β) + β * v^(α + β). -/
theorem weighted_am_gm {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) {α β : Nat} (hα : 0 < α) (hβ : 0 < β) :
    R.ofNat (α + β) * u ^ α * v ^ β ≤ R.ofNat α * u ^ (α + β) + R.ofNat β * v ^ (α + β) := by
  -- Use pow_convex_bound on u^(α+β) - v^(α+β) directly? Even cleaner:
  -- Note that for t ≥ 0, α * t^(α+β) + β ≥ (α+β) * t^α!
  rcases R.lt_trichotomy 0 v with hv_pos | hv0 | hneg
  · -- v > 0: let t = u / v ≥ 0
    let t := u / v
    have ht : 0 ≤ t := R.mul_nonneg hu (R.le_of_lt (R.inv_pos hv_pos))
    have ht_ineq : R.ofNat (α + β) * t ^ α ≤ R.ofNat α * t ^ (α + β) + R.ofNat β := by
      -- Apply pow_convex_bound to (t^α, 1) with exponent? No, apply pow_convex_bound to (u0, v0):
      -- Actually: α * t^α * (t^β - 1) - β * (t^α - 1) ≥ 0
      -- For t ≥ 1: t^β - 1 ≥ β * (t - 1) and t^α - 1 ≤ α * t^α * (t - 1)
      -- Wait: by pow_convex_bound:
      -- (1) applied to (t, 1) with n = β - 1: β * (t - 1) ≤ t^β - 1  (valid for ALL t ≥ 0!)
      -- (2) applied to (1, t) with n = α - 1: α * t^(α-1) * (1 - t) ≤ 1 - t^α  (valid for ALL t ≥ 0!)
      -- Multiply (2) by t ≥ 0: α * t^α * (1 - t) ≤ t * (1 - t^α) ... wait:
      -- From (2): α * t^(α-1) * (1 - t) ≤ 1 - t^α, i.e., t^α - 1 ≤ α * t^(α-1) * (t - 1)!
      -- Wait: for t ≥ 1, t^(α-1) ≤ t^α, so t^α - 1 ≤ α * t^α * (t - 1);
      -- for t ≤ 1, 1 - t ≥ 0 and t^(α-1) ≥ t^α, so 1 - t^α ≥ α * t^α * (1 - t), i.e., t^α - 1 ≤ α * t^α * (t - 1) STILL HOLDS!
      -- WHOA! BOTH (1) AND (2') HOLD FOR ALL t ≥ 0 SIMULTANEOUSLY!
      have h1 : R.ofNat β * (t - 1) ≤ t ^ β - 1 := by
        have hb := pow_convex_bound ht (R.le_of_lt R.zero_lt_one) (β - 1)
        have hβ_eq : β - 1 + 1 = β := Nat.sub_add_cancel hβ
        rw [hβ_eq, R.one_pow, R.one_pow, R.mul_one] at hb
        exact hb
      have h2 : t ^ α - 1 ≤ R.ofNat α * t ^ α * (t - 1) := by
        have ha := pow_convex_bound (R.le_of_lt R.zero_lt_one) ht (α - 1)
        have hα_eq : α - 1 + 1 = α := Nat.sub_add_cancel hα
        rw [hα_eq, R.one_pow] at ha
        have hcmp : R.ofNat α * t ^ α * (1 - t) ≤ R.ofNat α * t ^ (α - 1) * (1 - t) := by
          have hsq : 0 ≤ (1 - t) * (1 - t) := by
            rcases R.le_total t 1 with hle | hge
            · exact R.mul_nonneg (R.sub_nonneg.mpr hle) (R.sub_nonneg.mpr hle)
            · have h := R.mul_nonneg (R.sub_nonneg.mpr hge) (R.sub_nonneg.mpr hge)
              rwa [← R.neg_sub 1 t, R.neg_mul, R.mul_neg, R.neg_neg] at h
          have hnonneg : 0 ≤ R.ofNat α * t ^ (α - 1) * ((1 - t) * (1 - t)) :=
            R.mul_nonneg (R.mul_nonneg (R.ofNat_nonneg α) (R.pow_nonneg ht (α - 1))) hsq
          have heq : R.ofNat α * t ^ (α - 1) * ((1 - t) * (1 - t)) =
              R.ofNat α * t ^ (α - 1) * (1 - t) - R.ofNat α * t ^ α * (1 - t) := by
            have hpow : t ^ α = t ^ (α - 1) * t := by
              conv => lhs; rw [← hα_eq, R.pow_succ]
            have h1t : (1 - t) * (1 - t) = (1 - t) - t * (1 - t) := by
              conv => lhs; arg 1; rw [R.sub_eq_add_neg]
              rw [R.right_distrib, R.one_mul, R.neg_mul, ← R.sub_eq_add_neg]
            rw [hpow, h1t, R.sub_eq_add_neg (1 - t), R.left_distrib, R.mul_neg, ← R.sub_eq_add_neg]
            congr 1
            rw [← R.mul_assoc (R.ofNat α * t ^ (α - 1)), R.mul_assoc (R.ofNat α)]
          rw [heq] at hnonneg
          exact R.sub_nonneg.mp hnonneg
        have hle := R.le_trans hcmp ha
        have hneg := R.neg_le_neg hle
        rw [R.neg_sub, ← R.mul_neg, R.neg_sub] at hneg
        exact hneg
      have h1' := R.mul_le_mul_of_nonneg_left h1 (R.mul_nonneg (R.ofNat_nonneg α) (R.pow_nonneg ht α))
      have h2' := R.mul_le_mul_of_nonneg_left h2 (R.ofNat_nonneg β)
      have heq_mid : R.ofNat α * t ^ α * (R.ofNat β * (t - 1)) =
          R.ofNat β * (R.ofNat α * t ^ α * (t - 1)) := by
        rw [← R.mul_assoc (R.ofNat β), R.mul_comm (R.ofNat β) (R.ofNat α * t ^ α),
            R.mul_assoc (R.ofNat α * t ^ α)]
      rw [heq_mid] at h1'
      have hchain := R.le_trans h2' h1'
      -- hchain : β * (t^α - 1) ≤ α * t^α * (t^β - 1)
      have hl : R.ofNat β * (t ^ α - 1) = R.ofNat β * t ^ α - R.ofNat β := by
        rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg, R.mul_one, ← R.sub_eq_add_neg]
      have hr : R.ofNat α * t ^ α * (t ^ β - 1) = R.ofNat α * t ^ (α + β) - R.ofNat α * t ^ α := by
        rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg, R.mul_one, R.mul_assoc, ← R.pow_add, ← R.sub_eq_add_neg]
      rw [hl, hr] at hchain
      have hadd := R.add_le_add_right hchain (R.ofNat α * t ^ α + R.ofNat β)
      have hl2 : (R.ofNat β * t ^ α - R.ofNat β) + (R.ofNat α * t ^ α + R.ofNat β) =
          R.ofNat (α + β) * t ^ α := by
        rw [R.ofNat_add, R.right_distrib, R.sub_eq_add_neg, R.add_comm (R.ofNat α * t ^ α) (R.ofNat β),
            R.add_assoc (R.ofNat β * t ^ α), ← R.add_assoc (-R.ofNat β), R.neg_add_cancel,
            R.zero_add, R.add_comm]
      have hr2 : (R.ofNat α * t ^ (α + β) - R.ofNat α * t ^ α) + (R.ofNat α * t ^ α + R.ofNat β) =
          R.ofNat α * t ^ (α + β) + R.ofNat β := by
        rw [R.sub_eq_add_neg, R.add_assoc, ← R.add_assoc (-(R.ofNat α * t ^ α)),
            R.neg_add_cancel, R.zero_add]
      rwa [hl2, hr2] at hadd
    -- Multiply ht_ineq by v^(α + β) > 0
    have hvpow := R.pow_pos hv_pos (α + β)
    have hmul := R.mul_le_mul_of_nonneg_right ht_ineq (R.le_of_lt hvpow)
    have hvne : v ≠ 0 := R.ne_of_gt hv_pos
    have ht_pow : ∀ m : Nat, t ^ m * v ^ m = u ^ m := fun m => by
      rw [← R.mul_pow, R.div_mul_cancel hvne]
    have hl : R.ofNat (α + β) * t ^ α * v ^ (α + β) = R.ofNat (α + β) * u ^ α * v ^ β := by
      rw [R.pow_add v α β, ← R.mul_assoc, R.mul_assoc (R.ofNat (α + β)), ht_pow α]
    have hr : (R.ofNat α * t ^ (α + β) + R.ofNat β) * v ^ (α + β) =
        R.ofNat α * u ^ (α + β) + R.ofNat β * v ^ (α + β) := by
      rw [R.right_distrib, R.mul_assoc, ht_pow (α + β)]
    rwa [hl, hr] at hmul
  · subst hv0
    have h0β : (0 : R) ^ β = 0 := by
      have hβ_eq : β - 1 + 1 = β := Nat.sub_add_cancel hβ
      rw [← hβ_eq, R.pow_succ, R.mul_zero]
    have h0αβ : (0 : R) ^ (α + β) = 0 := by
      rw [R.pow_add, h0β, R.mul_zero]
    rw [h0β, h0αβ, R.mul_zero, R.mul_zero, R.add_zero]
    exact R.mul_nonneg (R.ofNat_nonneg α) (R.pow_nonneg hu (α + β))
  · exact absurd hneg hv

/-- Bisection lemma on R: for any x > 0, p ≥ 1, and ε > 0, there exists r > 0 with
    x ≤ r^p and r^p ≤ x + ε. (Used to prove Hölder's inequality without needing Cauchy limits.) -/
theorem exists_pow_approx_above {x ε : R} (hx : 0 < x) (hε : 0 < ε) {p : Nat} (hp : 0 < p) :
    ∃ r : R, 0 < r ∧ x ≤ r ^ p ∧ r ^ p ≤ x + ε := by
  let B : R := x + 1
  have hB_pos : 0 < B := R.lt_of_lt_of_le hx (by
    have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) x; rwa [R.add_zero] at this)
  have hB_pow : x ≤ B ^ p := by
    have h1 : (1 : R) ≤ B := by
      have := R.add_le_add_right (R.le_of_lt hx) 1; rwa [R.zero_add] at this
    have hpow_ge : ∀ m : Nat, 1 ≤ m → B ≤ B ^ m := by
      intro m hm; induction m with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => rw [R.pow_one]; exact R.le_refl B
        | succ j =>
          rw [R.pow_succ]
          calc B = B * 1 := (R.mul_one B).symm
            _ ≤ B ^ (j + 1) * 1 := R.mul_le_mul_of_nonneg_right (ih (Nat.succ_pos j)) (R.le_of_lt R.zero_lt_one)
            _ ≤ B ^ (j + 1) * B := R.mul_le_mul_of_nonneg_left h1 (R.pow_nonneg (R.le_of_lt hB_pos) _)
    exact R.le_trans (by have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) x; rwa [R.add_zero] at this)
      (hpow_ge p hp)
  -- Bisection step: for any k : Nat, there exist lo, hi with 0 ≤ lo ≤ hi ≤ B,
  -- lo^p ≤ x ≤ hi^p, and hi - lo = B / 2^k
  have hbisect : ∀ k : Nat, ∃ lo hi : R,
      0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ B ∧ lo ^ p ≤ x ∧ x ≤ hi ^ p ∧ hi - lo = B / (2 : R) ^ k := by
    intro k; induction k with
    | zero =>
      refine ⟨0, B, R.le_refl 0, R.le_of_lt hB_pos, R.le_refl B, ?_, hB_pow, ?_⟩
      · have h0 : (0 : R) ^ p = 0 := by rw [← Nat.sub_add_cancel hp, R.pow_succ, R.mul_zero]
        rw [h0]; exact R.le_of_lt hx
      · rw [R.pow_zero, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
        change B = B * R.inv 1
        have h1 : R.inv (1 : R) = 1 := by
          have := R.mul_inv_cancel (R.ne_of_gt R.zero_lt_one); rwa [R.one_mul] at this
        rw [h1, R.mul_one]
    | succ j ih =>
      rcases ih with ⟨lo, hi, hlo0, hlohi, hhiB, hlo_p, hhi_p, hlen⟩
      let mid := (lo + hi) / 2
      have hmid_lo : mid - lo = (hi - lo) / 2 := by
        have h1 : lo = lo * R.inv 2 + lo * R.inv 2 := (R.half_add_half lo).symm
        calc mid - lo = (lo + hi) * R.inv 2 - lo := rfl
          _ = (lo * R.inv 2 + hi * R.inv 2) + -(lo * R.inv 2 + lo * R.inv 2) := by
              rw [R.right_distrib, R.sub_eq_add_neg]; conv => lhs; arg 2; arg 1; rw [h1]
          _ = hi * R.inv 2 + -(lo * R.inv 2) := by
              rw [R.neg_add, R.add_comm (lo * R.inv 2) (hi * R.inv 2), R.add_assoc (hi * R.inv 2),
                  ← R.add_assoc (lo * R.inv 2), R.add_neg_cancel, R.zero_add]
          _ = (hi - lo) / 2 := by
              rw [← R.neg_mul, ← R.right_distrib, ← R.sub_eq_add_neg]; rfl
      have hhi_mid : hi - mid = (hi - lo) / 2 := by
        have h1 : hi = hi * R.inv 2 + hi * R.inv 2 := (R.half_add_half hi).symm
        calc hi - mid = hi - (lo + hi) * R.inv 2 := rfl
          _ = (hi * R.inv 2 + hi * R.inv 2) + -(lo * R.inv 2 + hi * R.inv 2) := by
              rw [R.right_distrib, R.sub_eq_add_neg]; conv => lhs; arg 1; rw [h1]
          _ = hi * R.inv 2 + -(lo * R.inv 2) := by
              rw [R.neg_add, R.add_comm (-(lo * R.inv 2)), ← R.add_assoc, R.add_assoc (hi * R.inv 2),
                  R.add_neg_cancel, R.add_zero]
          _ = (hi - lo) / 2 := by
              rw [← R.neg_mul, ← R.right_distrib, ← R.sub_eq_add_neg]; rfl
      have hhalf_len : (hi - lo) / 2 = B / (2 : R) ^ (j + 1) := by
        rw [hlen]
        change (B * R.inv ((2 : R) ^ j)) * R.inv 2 = B * R.inv ((2 : R) ^ j * 2)
        rw [R.mul_assoc]
        congr 1
        have h2j_ne : (2 : R) ^ j ≠ 0 := R.ne_of_gt (R.pow_pos (R.ofNat_pos (Nat.succ_pos 1)) j)
        have h2_ne : (2 : R) ≠ 0 := R.ne_of_gt (R.ofNat_pos (Nat.succ_pos 1))
        have hprod_ne : (2 : R) ^ j * 2 ≠ 0 := R.ne_of_gt (R.mul_pos (R.pow_pos (R.ofNat_pos (Nat.succ_pos 1)) j) (R.ofNat_pos (Nat.succ_pos 1)))
        have hmul : ((2 : R) ^ j * 2) * (R.inv ((2 : R) ^ j) * R.inv 2) = 1 := by
          rw [R.mul_assoc, ← R.mul_assoc 2, R.mul_comm 2 (R.inv ((2 : R) ^ j)), R.mul_assoc (R.inv ((2 : R) ^ j)),
              R.mul_inv_cancel h2_ne, R.mul_one, R.mul_inv_cancel h2j_ne]
        have hcancel : R.inv ((2 : R) ^ j * 2) * ((2 : R) ^ j * 2) = 1 := by
          rw [R.mul_comm, R.mul_inv_cancel hprod_ne]
        calc R.inv ((2 : R) ^ j) * R.inv 2 = 1 * (R.inv ((2 : R) ^ j) * R.inv 2) := (R.one_mul _).symm
          _ = (R.inv ((2 : R) ^ j * 2) * ((2 : R) ^ j * 2)) * (R.inv ((2 : R) ^ j) * R.inv 2) := by rw [hcancel]
          _ = R.inv ((2 : R) ^ j * 2) * (((2 : R) ^ j * 2) * (R.inv ((2 : R) ^ j) * R.inv 2)) := R.mul_assoc _ _ _
          _ = R.inv ((2 : R) ^ j * 2) := by rw [hmul, R.mul_one]
      have hstep_nn : 0 ≤ (hi - lo) / 2 :=
        R.mul_nonneg (R.sub_nonneg.mpr hlohi) (R.le_of_lt (R.inv_pos (R.ofNat_pos (Nat.succ_pos 1))))
      have hlo_mid : lo ≤ mid := R.sub_nonneg.mp (by rw [hmid_lo]; exact hstep_nn)
      have hmid_hi : mid ≤ hi := R.sub_nonneg.mp (by rw [hhi_mid]; exact hstep_nn)
      rcases R.le_total (mid ^ p) x with hle | hge
      · exact ⟨mid, hi, R.le_trans hlo0 hlo_mid, hmid_hi, hhiB, hle, hhi_p, by rw [hhi_mid, hhalf_len]⟩
      · exact ⟨lo, mid, hlo0, hlo_mid, R.le_trans hmid_hi hhiB, hlo_p, hge, by rw [hmid_lo, hhalf_len]⟩
  -- Choose k so that p * B^(p-1) * (B / 2^k) < ε, using 2^k ≥ k + 1
  have h2pow_ge : ∀ k : Nat, R.ofNat (k + 1) ≤ (2 : R) ^ k := by
    intro k; induction k with
    | zero => rw [R.pow_zero]; exact R.le_refl 1
    | succ j ih =>
      rw [R.pow_succ]
      have h1 : (2 : R) = 1 + 1 := by
        change R.ofNat 2 = R.ofNat 1 + R.ofNat 1; exact R.ofNat_add 1 1
      have h2j : (1 : R) ≤ (2 : R) ^ j := R.le_trans (R.ofNat_le_ofNat (Nat.succ_pos j)) ih
      calc R.ofNat (j + 2) = R.ofNat (j + 1) + 1 := R.ofNat_add (j + 1) 1
        _ ≤ (2 : R) ^ j + (2 : R) ^ j := R.add_le_add ih h2j
        _ = (2 : R) ^ j * (1 + 1) := by rw [R.left_distrib, R.mul_one]
        _ = (2 : R) ^ j * 2 := by rw [← h1]
  let C0 : R := R.ofNat p * B ^ p
  have hC0_nn : 0 ≤ C0 := R.mul_nonneg (R.ofNat_nonneg p) (R.pow_nonneg (R.le_of_lt hB_pos) p)
  rcases R.exists_div_nat_lt hC0_nn hε with ⟨N, hN, hN_lt⟩
  rcases hbisect (N - 1) with ⟨lo, hi, hlo0, hlohi, hhiB, hlo_p, hhi_p, hlen⟩
  have hhi_pos : 0 < hi := by
    rcases R.lt_trichotomy 0 hi with h | h0 | hneg
    · exact h
    · exfalso
      have h0p : hi ^ p = 0 := by rw [← h0, ← Nat.sub_add_cancel hp, R.pow_succ, R.mul_zero]
      rw [h0p] at hhi_p
      exact hhi_p hx
    · exact absurd hneg (R.le_trans hlo0 hlohi)
  refine ⟨hi, hhi_pos, hhi_p, ?_⟩
  -- hi^p - lo^p ≤ p * hi^(p-1) * (hi - lo) ≤ p * B^(p-1) * (B / 2^(N-1)) ≤ C0 / N < ε
  have hdiff_pow : hi ^ p - lo ^ p ≤ R.ofNat p * hi ^ (p - 1) * (hi - lo) := by
    have hneg := pow_convex_bound hlo0 (R.le_of_lt hhi_pos) (p - 1)
    rw [Nat.sub_add_cancel hp] at hneg
    have h1 := R.neg_le_neg hneg
    rwa [R.neg_sub, ← R.mul_neg, R.neg_sub] at h1
  have hdiff_B : hi ^ p - lo ^ p ≤ C0 / (2 : R) ^ (N - 1) := by
    have h1 : hi ^ (p - 1) ≤ B ^ (p - 1) := R.pow_le_pow_left (R.le_of_lt hhi_pos) hhiB (p - 1)
    have h2 : R.ofNat p * hi ^ (p - 1) * (hi - lo) ≤ R.ofNat p * B ^ (p - 1) * (B / (2 : R) ^ (N - 1)) := by
      rw [← hlen]
      exact R.mul_le_mul_of_nonneg_right (R.mul_le_mul_of_nonneg_left h1 (R.ofNat_nonneg p)) (R.sub_nonneg.mpr hlohi)
    have heq : R.ofNat p * B ^ (p - 1) * (B / (2 : R) ^ (N - 1)) = C0 / (2 : R) ^ (N - 1) := by
      change R.ofNat p * B ^ (p - 1) * (B * R.inv ((2 : R) ^ (N - 1))) =
        (R.ofNat p * B ^ p) * R.inv ((2 : R) ^ (N - 1))
      rw [← R.mul_assoc, R.mul_assoc (R.ofNat p), ← R.pow_succ, Nat.sub_add_cancel hp]
    exact R.le_trans hdiff_pow (heq ▸ h2)
  have hinv_le : R.inv ((2 : R) ^ (N - 1)) ≤ R.inv (R.ofNat N) := by
    have hge := h2pow_ge (N - 1)
    rw [Nat.sub_add_cancel hN] at hge
    have hN_pos : (0 : R) < R.ofNat N := R.ofNat_pos hN
    have h2_pos : (0 : R) < (2 : R) ^ (N - 1) := R.pow_pos (R.ofNat_pos (Nat.succ_pos 1)) (N - 1)
    have h1 := R.mul_le_mul_of_nonneg_left hge (R.le_of_lt (R.mul_pos (R.inv_pos h2_pos) (R.inv_pos hN_pos)))
    have hl : R.inv ((2 : R) ^ (N - 1)) * R.inv (R.ofNat N) * R.ofNat N = R.inv ((2 : R) ^ (N - 1)) := by
      rw [R.mul_assoc, R.mul_comm (R.inv (R.ofNat N)), R.mul_inv_cancel (R.ofNat_ne_zero hN), R.mul_one]
    have hr : R.inv ((2 : R) ^ (N - 1)) * R.inv (R.ofNat N) * (2 : R) ^ (N - 1) = R.inv (R.ofNat N) := by
      rw [R.mul_comm (R.inv ((2 : R) ^ (N - 1))), R.mul_assoc, R.mul_comm (R.inv ((2 : R) ^ (N - 1))),
          R.mul_inv_cancel (R.ne_of_gt h2_pos), R.mul_one]
    rwa [hl, hr] at h1
  have hdiff_lt : hi ^ p - lo ^ p < ε :=
    R.lt_of_le_of_lt (R.le_trans hdiff_B (R.mul_le_mul_of_nonneg_left hinv_le hC0_nn)) hN_lt
  have hhi_le : hi ^ p ≤ lo ^ p + ε := by
    have h := R.add_le_add_left (R.le_of_lt hdiff_lt) (lo ^ p)
    rwa [R.sub_eq_add_neg, R.add_comm (hi ^ p) (-(lo ^ p)), ← R.add_assoc, R.add_neg_cancel, R.zero_add] at h
  exact R.le_trans hhi_le (R.add_le_add_right hlo_p ε)

/-- Algebraic Hölder inequality: if (α + β) * r^α * J ≤ α * r^(α + β) * C + β * I for all r > 0,
    with C > 0, I > 0, J ≥ 0, α, β ≥ 1, then J^(α + β) ≤ C^α * I^β. -/
theorem holder_from_am_gm {C I J : R} (hC : 0 < C) (hI : 0 < I) (hJ : 0 ≤ J)
    {α β : Nat} (hα : 0 < α) (_hβ : 0 < β)
    (h : ∀ r : R, 0 < r → R.ofNat (α + β) * r ^ α * J ≤ R.ofNat α * r ^ (α + β) * C + R.ofNat β * I) :
    J ^ (α + β) ≤ C ^ α * I ^ β := by
  have hp : 0 < α + β := Nat.add_pos_left hα β
  have hαβ_pos : (0 : R) < R.ofNat (α + β) := R.ofNat_pos hp
  -- Show (I / C)^α * J^(α + β) ≤ I^(α + β) by showing for all δ > 0, (I / C)^α * J^(α + β) ≤ (I + δ)^(α + β)
  -- Equivalently, show for all δ > 0, there is r > 0 with I / C ≤ r^(α + β) and r^α * J ≤ I + δ
  have hstep : ∀ δ : R, 0 < δ → (I / C) ^ α * J ^ (α + β) ≤ (I + δ) ^ (α + β) := by
    intro δ hδ
    let ε := δ / C
    have hε : 0 < ε := R.div_pos hδ hC
    rcases exists_pow_approx_above (R.div_pos hI hC) hε hp with ⟨r, hr, hlo, hhi⟩
    have hr_bound := h r hr
    have hC_bound : R.ofNat α * r ^ (α + β) * C ≤ R.ofNat α * I + R.ofNat α * δ := by
      have h1 := R.mul_le_mul_of_nonneg_right hhi (R.le_of_lt hC)
      rw [R.right_distrib, R.div_mul_cancel (R.ne_of_gt hC), R.div_mul_cancel (R.ne_of_gt hC)] at h1
      have h2 := R.mul_le_mul_of_nonneg_left h1 (R.ofNat_nonneg α)
      rwa [R.left_distrib, ← R.mul_assoc] at h2
    have hrhs : R.ofNat α * r ^ (α + β) * C + R.ofNat β * I ≤ R.ofNat (α + β) * (I + δ) := by
      have h1 := R.add_le_add_right hC_bound (R.ofNat β * I)
      have h2 : R.ofNat α * I + R.ofNat α * δ + R.ofNat β * I ≤
          R.ofNat α * I + R.ofNat α * δ + (R.ofNat β * I + R.ofNat β * δ) := by
        apply R.add_le_add_left
        have := R.add_le_add_left (R.mul_nonneg (R.ofNat_nonneg β) (R.le_of_lt hδ)) (R.ofNat β * I)
        rwa [R.add_zero] at this
      have h3 : R.ofNat α * I + R.ofNat α * δ + (R.ofNat β * I + R.ofNat β * δ) =
          R.ofNat (α + β) * (I + δ) := by
        rw [R.ofNat_add, R.right_distrib, R.left_distrib, R.left_distrib]
      exact R.le_trans h1 (h3 ▸ h2)
    have hle_tot := R.le_trans hr_bound hrhs
    -- Divide by R.ofNat (α + β) > 0: r^α * J ≤ I + δ
    have hrJ : r ^ α * J ≤ I + δ := by
      have h1 := R.mul_le_mul_of_nonneg_left hle_tot (R.le_of_lt (R.inv_pos hαβ_pos))
      have hl : R.inv (R.ofNat (α + β)) * (R.ofNat (α + β) * r ^ α * J) = r ^ α * J := by
        rw [R.mul_assoc (R.ofNat (α + β)), ← R.mul_assoc, R.mul_comm (R.inv _),
            R.mul_inv_cancel (R.ofNat_ne_zero hp), R.one_mul]
      have hr' : R.inv (R.ofNat (α + β)) * (R.ofNat (α + β) * (I + δ)) = I + δ := by
        rw [← R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel (R.ofNat_ne_zero hp), R.one_mul]
      rwa [hl, hr'] at h1
    have hpow := R.pow_le_pow_left (R.mul_nonneg (R.pow_nonneg (R.le_of_lt hr) α) hJ) hrJ (α + β)
    rw [R.mul_pow, ← R.pow_mul, Nat.mul_comm α (α + β), R.pow_mul] at hpow
    have hlo_pow := R.pow_le_pow_left (R.le_of_lt (R.div_pos hI hC)) hlo α
    exact R.le_trans (R.mul_le_mul_of_nonneg_right hlo_pow (R.pow_nonneg hJ (α + β))) hpow
  -- Pass to δ → 0: (I / C)^α * J^(α + β) ≤ I^(α + β)
  have hmain : (I / C) ^ α * J ^ (α + β) ≤ I ^ (α + β) := by
    apply R.le_of_forall_pos_le_add; intro ε hε
    let M : R := R.ofNat (α + β) * (I + 1) ^ (α + β)
    have hM_pos : 0 < M := R.mul_pos hαβ_pos (R.pow_pos (R.lt_of_lt_of_le hI (by
      have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) I; rwa [R.add_zero] at this)) (α + β))
    rcases R.min_pos (R.div_pos hε hM_pos) R.zero_lt_one with ⟨δ, hδ, hδ_eps, hδ_1⟩
    have hst := hstep δ hδ
    have hdiff : (I + δ) ^ (α + β) - I ^ (α + β) ≤ M * δ := by
      have hneg := pow_convex_bound (R.le_of_lt hI) (R.le_of_lt (R.add_lt_add_left hδ I |> fun h => by
        rwa [R.add_zero] at h |> R.lt_trans hI)) (α + β - 1)
      rw [Nat.sub_add_cancel hp] at hneg
      have h1 := R.neg_le_neg hneg
      rw [R.neg_sub, ← R.mul_neg, R.neg_sub] at h1
      have hsub : (I + δ) - I = δ := by
        rw [R.sub_eq_add_neg, R.add_comm I δ, R.add_assoc, R.add_neg_cancel, R.add_zero]
      rw [hsub] at h1
      have hI1 : I + δ ≤ I + 1 := R.add_le_add_left hδ_1 I
      have hIδ_nn : 0 ≤ I + δ := R.le_of_lt (R.lt_trans hI (by have := R.add_lt_add_left hδ I; rwa [R.add_zero] at this))
      have hI1_nn : 0 ≤ I + 1 := R.le_trans hIδ_nn hI1
      have hpow1 : (I + δ) ^ (α + β - 1) ≤ (I + 1) ^ (α + β) := by
        have hA := R.pow_le_pow_left hIδ_nn hI1 (α + β - 1)
        have h1le : (1 : R) ≤ I + 1 := by
          have := R.add_le_add_right (R.le_of_lt hI) 1; rwa [R.zero_add] at this
        calc (I + δ) ^ (α + β - 1) ≤ (I + 1) ^ (α + β - 1) := hA
          _ = (I + 1) ^ (α + β - 1) * 1 := (R.mul_one _).symm
          _ ≤ (I + 1) ^ (α + β - 1) * (I + 1) := R.mul_le_mul_of_nonneg_left h1le (R.pow_nonneg hI1_nn _)
          _ = (I + 1) ^ (α + β) := by rw [← R.pow_succ, Nat.sub_add_cancel hp]
      exact R.le_trans h1 (R.mul_le_mul_of_nonneg_right
        (R.mul_le_mul_of_nonneg_left hpow1 (R.ofNat_nonneg _)) (R.le_of_lt hδ))
    have hMδ : M * δ ≤ ε := by
      have h1 := R.mul_le_mul_of_nonneg_left hδ_eps (R.le_of_lt hM_pos)
      rwa [R.mul_comm M (ε / M), R.div_mul_cancel (R.ne_of_gt hM_pos)] at h1
    have hIδ_le : (I + δ) ^ (α + β) ≤ I ^ (α + β) + ε := by
      have h := R.add_le_add_left (R.le_trans hdiff hMδ) (I ^ (α + β))
      rwa [R.sub_eq_add_neg, R.add_comm ((I + δ) ^ (α + β)), ← R.add_assoc, R.add_neg_cancel, R.zero_add] at h
    exact R.le_trans hst hIδ_le
  -- Multiply hmain by C^α > 0 and divide by I^α > 0
  have hCα_pos := R.pow_pos hC α
  have hIα_pos := R.pow_pos hI α
  have h1 := R.mul_le_mul_of_nonneg_left hmain (R.le_of_lt hCα_pos)
  have hl : C ^ α * ((I / C) ^ α * J ^ (α + β)) = I ^ α * J ^ (α + β) := by
    rw [← R.mul_assoc, ← R.mul_pow, R.mul_comm C (I / C), R.div_mul_cancel (R.ne_of_gt hC)]
  have hr : C ^ α * I ^ (α + β) = I ^ α * (C ^ α * I ^ β) := by
    rw [R.pow_add I α β, ← R.mul_assoc, R.mul_comm (C ^ α) (I ^ α), R.mul_assoc]
  rw [hl, hr] at h1
  have h2 := R.mul_le_mul_of_nonneg_left h1 (R.le_of_lt (R.inv_pos hIα_pos))
  rw [← R.mul_assoc, ← R.mul_assoc, R.mul_comm (R.inv (I ^ α)), R.mul_inv_cancel (R.ne_of_gt hIα_pos),
      R.one_mul, R.one_mul] at h2
  exact h2

/-- Tail domination implies ∫_a^b (x - a)^k * (f(x) - (x - a)) dx ≥ 0 for all k ≥ 1.
    Proved directly from discrete Abel summation on uniform partitions + limit N → ∞. -/
theorem integral_tail_power_ge {a b : R} (hab : a ≤ b) {f : R → R} {k : Nat} (hk : 0 < k)
    {M : R} (hM : 0 ≤ M) (hbd : ∀ x, a ≤ x → x ≤ b → R.absR (f x - (x - a)) ≤ M)
    (hint_sub : ∀ c d, a ≤ c → c ≤ d → d ≤ b → ∃ I, HasRiemannIntegral (fun t => f t - (t - a)) c d I)
    (htail : ∀ x, a ≤ x → x ≤ b → ∀ T, HasRiemannIntegral (fun t => f t - (t - a)) x b T → 0 ≤ T)
    (hint_prod : ∀ c d, a ≤ c → c ≤ d → d ≤ b →
      ∃ K, HasRiemannIntegral (fun x => (x - a) ^ k * (f x - (x - a))) c d K)
    {K0 : R} (hK0 : HasRiemannIntegral (fun x => (x - a) ^ k * (f x - (x - a))) a b K0) :
    0 ≤ K0 := by
  apply R.le_of_forall_pos_le_add; intro ε hε
  -- We show -K0 ≤ ε, i.e., 0 ≤ K0 + ε
  let L := b - a
  have hL : 0 ≤ L := R.sub_nonneg.mpr hab
  have hL1 : 0 ≤ L + 1 := R.le_trans hL (by have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) L; rwa [R.add_zero] at this)
  let B : R := R.ofNat k * (L + 1) ^ k * M * L * L
  have hB : 0 ≤ B := R.mul_nonneg (R.mul_nonneg (R.mul_nonneg (R.mul_nonneg (R.ofNat_nonneg k) (R.pow_nonneg hL1 k)) hM) hL) hL
  rcases R.exists_div_nat_lt hB hε with ⟨N, hN, hN_lt⟩
  let h := L / R.ofNat N
  have hh_nn : 0 ≤ h := R.mul_nonneg hL (R.le_of_lt (R.inv_pos (R.ofNat_pos hN)))
  let pts : Nat → R := fun i => a + R.ofNat i * h
  have hpts_0 : pts 0 = a := by change a + (0 : R) * h = a; rw [R.zero_mul, R.add_zero]
  have hpts_N : pts N = b := by
    change a + R.ofNat N * (L / R.ofNat N) = b
    rw [R.mul_comm (R.ofNat N), R.div_mul_cancel (R.ofNat_ne_zero hN)]
    change a + (b - a) = b
    rw [R.sub_eq_add_neg, R.add_comm b (-a), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
  have hpts_step : ∀ i, pts (i + 1) - pts i = h := fun i => by
    change (a + R.ofNat (i + 1) * h) - (a + R.ofNat i * h) = h
    rw [R.ofNat_add i 1, R.right_distrib]
    have h1 : (R.ofNat 1 : R) * h = h := R.one_mul h
    rw [h1, ← R.add_assoc, R.sub_eq_add_neg, R.add_comm (a + R.ofNat i * h), R.add_assoc,
        R.add_neg_cancel, R.add_zero]
  have hpts_mono : ∀ i j, i ≤ j → pts i ≤ pts j := fun i j hij => by
    change a + R.ofNat i * h ≤ a + R.ofNat j * h
    exact R.add_le_add_left (R.mul_le_mul_of_nonneg_right (R.ofNat_le_ofNat hij) hh_nn) a
  have hpts_in : ∀ i, i ≤ N → a ≤ pts i ∧ pts i ≤ b := fun i hi =>
    ⟨hpts_0 ▸ hpts_mono 0 i (Nat.zero_le i), hpts_N ▸ hpts_mono i N hi⟩
  -- Define T(i) = ∫_{pts i}^b (f(t) - (t - a)) dt for i ≤ N (and 0 for i > N)
  let T : Nat → R := fun i =>
    if hi : i ≤ N then Classical.choose (hint_sub (pts i) b (hpts_in i hi).1 (hpts_in i hi).2 (R.le_refl b))
    else 0
  have hT_int : ∀ i, (hi : i ≤ N) → HasRiemannIntegral (fun t => f t - (t - a)) (pts i) b (T i) := fun i hi => by
    dsimp [T]; simp only [hi, ↓reduceDIte]
    exact Classical.choose_spec (hint_sub (pts i) b (hpts_in i hi).1 (hpts_in i hi).2 (R.le_refl b))
  have hT_nn : ∀ i, i ≤ N → 0 ≤ T i := fun i hi =>
    htail (pts i) (hpts_in i hi).1 (hpts_in i hi).2 (T i) (hT_int i hi)
  have hT_N : T N = 0 := by
    have h1 := hT_int N (Nat.le_refl N)
    rw [hpts_N] at h1
    have h0 : HasRiemannIntegral (fun t => f t - (t - a)) b b 0 := fun ε' hε' =>
      ⟨1, R.zero_lt_one, fun P _ => by
        have hzero : P.riemannSum (fun t => f t - (t - a)) = 0 := by
          unfold TaggedPartition.riemannSum
          have hpts_eq : ∀ j, j ≤ P.n → P.pts j = b := by
            intro j hj
            have hpts_m : ∀ r s, r ≤ s → s ≤ P.n → P.pts r ≤ P.pts s := by
              intro r s hrs hsn; induction s with
              | zero => rw [Nat.eq_zero_of_le_zero hrs]; exact R.le_refl _
              | succ m ih =>
                rcases Nat.eq_or_lt_of_le hrs with rfl | hlt
                · exact R.le_refl _
                · exact R.le_trans (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hsn)) (P.hmono m (Nat.lt_of_succ_le hsn))
            have hlo := hpts_m 0 j (Nat.zero_le j) hj; rw [P.hstart] at hlo
            have hhi := hpts_m j P.n hj (Nat.le_refl P.n); rw [P.hend] at hhi
            exact R.le_antisymm hhi hlo
          have heq : finSum P.n (fun j => (f (P.tags j) - (P.tags j - a)) * (P.pts (j + 1) - P.pts j)) =
              finSum P.n (fun _ => (0 : R)) :=
            finSum_congr (fun j hj => by
              rw [hpts_eq (j + 1) hj, hpts_eq j (Nat.le_of_lt hj), R.sub_self, R.mul_zero])
          rw [heq, finSum_const, R.mul_zero]
        rw [hzero, R.sub_self, R.absR_of_nonneg (R.le_refl 0)]; exact hε'⟩
    exact HasRiemannIntegral.unique (R.le_refl b) h1 h0
  let Ksub : Nat → R := fun i =>
    if hi : i < N then
      Classical.choose (hint_prod (pts i) (pts (i + 1)) (hpts_in i (Nat.le_of_lt hi)).1
        (hpts_mono i (i + 1) (Nat.le_succ i)) (hpts_in (i + 1) hi).2)
    else 0
  have hKsub_int : ∀ i, (hi : i < N) →
      HasRiemannIntegral (fun x => (x - a) ^ k * (f x - (x - a))) (pts i) (pts (i + 1)) (Ksub i) := fun i hi => by
    dsimp [Ksub]; simp only [hi, ↓reduceDIte]
    exact Classical.choose_spec (hint_prod (pts i) (pts (i + 1)) (hpts_in i (Nat.le_of_lt hi)).1
      (hpts_mono i (i + 1) (Nat.le_succ i)) (hpts_in (i + 1) hi).2)
  have hK_sum : ∀ m, (hm : m ≤ N) →
      ∀ Im, HasRiemannIntegral (fun x => (x - a) ^ k * (f x - (x - a))) a (pts m) Im →
      finSum m Ksub = Im := by
    intro m hm; induction m with
    | zero =>
      intro Im hIm
      rw [finSum_zero]
      rw [hpts_0] at hIm
      have h0 : HasRiemannIntegral (fun x => (x - a) ^ k * (f x - (x - a))) a a 0 := fun ε' hε' =>
        ⟨1, R.zero_lt_one, fun P _ => by
          have hzero : P.riemannSum (fun x => (x - a) ^ k * (f x - (x - a))) = 0 := by
            unfold TaggedPartition.riemannSum
            have hpts_eq : ∀ j, j ≤ P.n → P.pts j = a := by
              intro j hj
              have hpts_m : ∀ r s, r ≤ s → s ≤ P.n → P.pts r ≤ P.pts s := by
                intro r s hrs hsn; induction s with
                | zero => rw [Nat.eq_zero_of_le_zero hrs]; exact R.le_refl _
                | succ m ih =>
                  rcases Nat.eq_or_lt_of_le hrs with rfl | hlt
                  · exact R.le_refl _
                  · exact R.le_trans (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hsn)) (P.hmono m (Nat.lt_of_succ_le hsn))
              have hlo := hpts_m 0 j (Nat.zero_le j) hj; rw [P.hstart] at hlo
              have hhi := hpts_m j P.n hj (Nat.le_refl P.n); rw [P.hend] at hhi
              exact R.le_antisymm hhi hlo
            have heq : finSum P.n (fun j => (P.tags j - a) ^ k * (f (P.tags j) - (P.tags j - a)) * (P.pts (j + 1) - P.pts j)) =
                finSum P.n (fun _ => (0 : R)) :=
              finSum_congr (fun j hj => by
                rw [hpts_eq (j + 1) hj, hpts_eq j (Nat.le_of_lt hj), R.sub_self, R.mul_zero])
            rw [heq, finSum_const, R.mul_zero]
          rw [hzero, R.sub_self, R.absR_of_nonneg (R.le_refl 0)]; exact hε'⟩
      exact HasRiemannIntegral.unique (R.le_refl a) h0 hIm
    | succ j ih =>
      intro Im hIm
      rcases hint_prod a (pts j) (R.le_refl a) (hpts_in j (Nat.le_of_lt hm)).1 (hpts_in j (Nat.le_of_lt hm)).2 with ⟨Ij, hIj⟩
      have heq_j := ih (Nat.le_of_lt hm) Ij hIj
      have hadd := HasRiemannIntegral.add_interval (hpts_in j (Nat.le_of_lt hm)).1
        (hpts_mono j (j + 1) (Nat.le_succ j)) hIj (hKsub_int j hm) hIm
      rw [finSum_succ, heq_j, hadd]
  have hK0_eq : finSum N Ksub = K0 := hK_sum N (Nat.le_refl N) K0 (hpts_N.symm ▸ hK0)
  -- On each subinterval [pts i, pts (i+1)], compare Ksub i with (pts i - a)^k * (T i - T (i+1))
  let w : Nat → R := fun i => (pts i - a) ^ k
  have hw0 : w 0 = 0 := by
    dsimp [w]; rw [hpts_0, R.sub_self, ← Nat.sub_add_cancel hk, R.pow_succ, R.mul_zero]
  have hsub_err : ∀ i, i < N →
      w i * (T i - T (i + 1)) - Ksub i ≤ R.ofNat k * (L + 1) ^ k * M * h * h := by
    intro i hi
    rcases hint_sub (pts i) (pts (i + 1)) (hpts_in i (Nat.le_of_lt hi)).1
      (hpts_mono i (i + 1) (Nat.le_succ i)) (hpts_in (i + 1) hi).2 with ⟨di, hdi⟩
    have hdi_eq : di = T i - T (i + 1) := by
      have hadd := HasRiemannIntegral.add_interval (hpts_mono i (i + 1) (Nat.le_succ i))
        (hpts_in (i + 1) hi).2 hdi (hT_int (i + 1) hi) (hT_int i (Nat.le_of_lt hi))
      have h1 := congrArg (fun z => z - T (i + 1)) hadd
      rwa [R.sub_eq_add_neg (di + _), R.add_assoc, R.add_neg_cancel, R.add_zero] at h1
    rw [← hdi_eq]
    have hdiff_int := HasRiemannIntegral.sub (HasRiemannIntegral.smul (w i) hdi) (hKsub_int i hi)
    have hconst_int := HasRiemannIntegral.const (R.ofNat k * (L + 1) ^ k * M * h) (pts i) (pts (i + 1))
    rw [hpts_step i] at hconst_int
    apply HasRiemannIntegral.mono (hpts_mono i (i + 1) (Nat.le_succ i)) _ hdiff_int hconst_int
    intro x hx_lo hx_hi
    -- w i * (f x - (x - a)) - (x - a)^k * (f x - (x - a)) = ((pts i - a)^k - (x - a)^k) * (f x - (x - a))
    have hfac : w i * (f x - (x - a)) - (x - a) ^ k * (f x - (x - a)) =
        (w i - (x - a) ^ k) * (f x - (x - a)) := by
      rw [R.sub_eq_add_neg (w i), R.right_distrib, R.neg_mul, ← R.sub_eq_add_neg]
    rw [hfac]
    have hxa_nn : 0 ≤ x - a := R.sub_nonneg.mpr (R.le_trans (hpts_in i (Nat.le_of_lt hi)).1 hx_lo)
    have hxa_le : x - a ≤ L := R.add_le_add_right (R.le_trans hx_hi (hpts_in (i + 1) hi).2) (-a)
    have hpi_nn : 0 ≤ pts i - a := R.sub_nonneg.mpr (hpts_in i (Nat.le_of_lt hi)).1
    have hpi_le : pts i - a ≤ x - a := R.add_le_add_right hx_lo (-a)
    have hdx : (x - a) - (pts i - a) ≤ h := by
      have heq : (x - a) - (pts i - a) = x - pts i := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg,
            R.add_assoc, R.add_comm (-pts i) a, ← R.add_assoc (-a), R.neg_add_cancel, R.zero_add,
            ← R.sub_eq_add_neg]
      rw [heq, ← hpts_step i]
      exact R.add_le_add_right hx_hi (-pts i)
    -- |(pts i - a)^k - (x - a)^k| = (x - a)^k - (pts i - a)^k ≤ k * (L + 1)^k * h
    have hpow_diff : (x - a) ^ k - (pts i - a) ^ k ≤ R.ofNat k * (L + 1) ^ k * h := by
      have h1 := pow_convex_bound hpi_nn hxa_nn (k - 1)
      rw [Nat.sub_add_cancel hk] at h1
      have h2 := R.neg_le_neg h1
      rw [R.neg_sub, ← R.mul_neg, R.neg_sub] at h2
      have h3 : (x - a) ^ (k - 1) ≤ (L + 1) ^ k := by
        have hxa1 : x - a ≤ L + 1 := R.le_trans hxa_le (by
          have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) L; rwa [R.add_zero] at this)
        have h1le : (1 : R) ≤ L + 1 := by
          have := R.add_le_add_right hL 1; rwa [R.zero_add] at this
        calc (x - a) ^ (k - 1) ≤ (L + 1) ^ (k - 1) := R.pow_le_pow_left hxa_nn hxa1 (k - 1)
          _ = (L + 1) ^ (k - 1) * 1 := (R.mul_one _).symm
          _ ≤ (L + 1) ^ (k - 1) * (L + 1) := R.mul_le_mul_of_nonneg_left h1le (R.pow_nonneg hL1 _)
          _ = (L + 1) ^ k := by rw [← R.pow_succ, Nat.sub_add_cancel hk]
      exact R.le_trans h2 (R.le_trans
        (R.mul_le_mul_of_nonneg_right (R.mul_le_mul_of_nonneg_left h3 (R.ofNat_nonneg k)) (R.sub_nonneg.mpr hpi_le))
        (R.mul_le_mul_of_nonneg_left hdx (R.mul_nonneg (R.ofNat_nonneg k) (R.pow_nonneg hL1 k))))
    have habs_w : R.absR (w i - (x - a) ^ k) ≤ R.ofNat k * (L + 1) ^ k * h := by
      rw [R.absR_sub_comm]
      have hnn : 0 ≤ (x - a) ^ k - w i := R.sub_nonneg.mpr (R.pow_le_pow_left hpi_nn hpi_le k)
      rw [R.absR_of_nonneg hnn]; exact hpow_diff
    have habs_f : R.absR (f x - (x - a)) ≤ M :=
      hbd x (R.le_trans (hpts_in i (Nat.le_of_lt hi)).1 hx_lo) (R.le_trans hx_hi (hpts_in (i + 1) hi).2)
    have hprod_le : (w i - (x - a) ^ k) * (f x - (x - a)) ≤
        (R.ofNat k * (L + 1) ^ k * h) * M :=
      R.le_trans (R.le_absR_self _) (by
        rw [R.absR_mul]
        exact R.le_trans (R.mul_le_mul_of_nonneg_right habs_w (R.absR_nonneg _))
          (R.mul_le_mul_of_nonneg_left habs_f (R.mul_nonneg (R.mul_nonneg (R.ofNat_nonneg k) (R.pow_nonneg hL1 k)) hh_nn)))
    have hr_eq : (R.ofNat k * (L + 1) ^ k * h) * M = R.ofNat k * (L + 1) ^ k * M * h := by
      rw [R.mul_assoc, R.mul_comm h M, ← R.mul_assoc]
    rwa [hr_eq] at hprod_le
  -- Sum hsub_err over i = 0..N-1
  have hsum_err : finSum N (fun i => w i * (T i - T (i + 1))) - finSum N Ksub ≤ B / R.ofNat N := by
    rw [← finSum_sub]
    have h1 := finSum_le hsub_err
    rw [finSum_const] at h1
    have hr : R.ofNat N * (R.ofNat k * (L + 1) ^ k * M * h * h) = B / R.ofNat N := by
      change R.ofNat N * (R.ofNat k * (L + 1) ^ k * M * (L / R.ofNat N) * (L / R.ofNat N)) =
        (R.ofNat k * (L + 1) ^ k * M * L * L) / R.ofNat N
      have hNne := R.ofNat_ne_zero hN
      have hNh : R.ofNat N * (L / R.ofNat N) = L := by
        rw [R.mul_comm, R.div_mul_cancel hNne]
      calc R.ofNat N * (R.ofNat k * (L + 1) ^ k * M * (L / R.ofNat N) * (L / R.ofNat N))
          = R.ofNat k * (L + 1) ^ k * M * (R.ofNat N * (L / R.ofNat N)) * (L / R.ofNat N) := by
              rw [← R.mul_assoc (R.ofNat N), ← R.mul_assoc (R.ofNat N),
                  R.mul_comm (R.ofNat N) (R.ofNat k * (L + 1) ^ k * M), R.mul_assoc (R.ofNat k * (L + 1) ^ k * M)]
        _ = R.ofNat k * (L + 1) ^ k * M * L * (L * R.inv (R.ofNat N)) := by rw [hNh]; rfl
        _ = (R.ofNat k * (L + 1) ^ k * M * L * L) / R.ofNat N := by rw [← R.mul_assoc]; rfl
    rwa [hr] at h1
  -- By Abel summation, finSum N (fun i => w i * (T i - T (i + 1))) ≥ 0
  have habel_nn : 0 ≤ finSum N (fun i => w i * (T i - T (i + 1))) := by
    rw [finSum_abel N w T hw0 hT_N]
    apply finSum_nonneg; intro i hi
    have hw_inc : 0 ≤ w (i + 1) - w i := R.sub_nonneg.mpr (R.pow_le_pow_left
      (R.sub_nonneg.mpr (hpts_in i (Nat.le_of_lt hi)).1)
      (R.add_le_add_right (hpts_mono i (i + 1) (Nat.le_succ i)) (-a)) k)
    exact R.mul_nonneg hw_inc (hT_nn (i + 1) hi)
  -- Combine: 0 - K0 ≤ finSum - K0 ≤ B / N < ε, so 0 ≤ K0 + ε
  rw [hK0_eq] at hsum_err
  have h1 : -K0 ≤ ε := by
    have hA : -K0 ≤ finSum N (fun i => w i * (T i - T (i + 1))) - K0 := by
      have := R.add_le_add_right habel_nn (-K0); rwa [R.zero_add] at this
    exact R.le_trans hA (R.le_trans hsum_err (R.le_of_lt hN_lt))
  have h2 := R.add_le_add_left h1 K0
  rwa [R.add_neg_cancel] at h2

/-- Integral Chebyshev inequality: for h ≥ 0, p decreasing, q increasing on [a, b],
    (∫ h*p) * (∫ h*q) ≥ (∫ h) * (∫ h*p*q). Proved directly from discrete Chebyshev on tagged partitions. -/
theorem chebyshev_integral {a b : R} (hab : a ≤ b) {h p q : R → R}
    (hh_nn : ∀ x, a ≤ x → x ≤ b → 0 ≤ h x)
    (hp_dec : ∀ x y, a ≤ x → x ≤ y → y ≤ b → p y ≤ p x)
    (hq_inc : ∀ x y, a ≤ x → x ≤ y → y ≤ b → q x ≤ q y)
    {Ih Ihp Ihq Ihpq : R}
    (hIh : HasRiemannIntegral h a b Ih)
    (hIhp : HasRiemannIntegral (fun x => h x * p x) a b Ihp)
    (hIhq : HasRiemannIntegral (fun x => h x * q x) a b Ihq)
    (hIhpq : HasRiemannIntegral (fun x => h x * p x * q x) a b Ihpq) :
    Ih * Ihpq ≤ Ihp * Ihq := by
  -- Discrete Chebyshev identity for any tagged partition P:
  -- S(h) * S(h*p*q) ≤ S(h*p) * S(h*q)
  have hdisc : ∀ P : TaggedPartition a b,
      P.riemannSum h * P.riemannSum (fun x => h x * p x * q x) ≤
      P.riemannSum (fun x => h x * p x) * P.riemannSum (fun x => h x * q x) := by
    intro P
    let w : Nat → R := fun i => h (P.tags i) * (P.pts (i + 1) - P.pts i)
    let pv : Nat → R := fun i => p (P.tags i)
    let qv : Nat → R := fun i => q (P.tags i)
    have hw_nn : ∀ i, i < P.n → 0 ≤ w i := fun i hi =>
      R.mul_nonneg (hh_nn _ (P.tag_bounds hi).1 (P.tag_bounds hi).2) (R.sub_nonneg.mpr (P.hmono i hi))
    have hpq_nn : ∀ i j, i < P.n → j < P.n → 0 ≤ (pv i - pv j) * (qv j - qv i) := fun i j hi hj => by
      have ⟨hi1, hi2⟩ := P.tag_bounds hi
      have ⟨hj1, hj2⟩ := P.tag_bounds hj
      rcases R.le_total (P.tags i) (P.tags j) with hle | hge
      · exact R.mul_nonneg (R.sub_nonneg.mpr (hp_dec _ _ hi1 hle hj2))
          (R.sub_nonneg.mpr (hq_inc _ _ hi1 hle hj2))
      · have h1 := R.mul_nonneg (R.sub_nonneg.mpr (hp_dec _ _ hj1 hge hi2))
          (R.sub_nonneg.mpr (hq_inc _ _ hj1 hge hi2))
        rwa [← R.neg_sub (pv i) (pv j), ← R.neg_sub (qv j) (qv i), R.neg_mul, R.mul_neg, R.neg_neg] at h1
    -- Double sum identity:
    -- ∑_i ∑_j w_i * w_j * (pv_i - pv_j) * (qv_j - qv_i) = 2 * ( (∑ w_i pv_i)(∑ w_j qv_j) - (∑ w_i)(∑ w_j pv_j qv_j) )
    have hdbl_nn : 0 ≤ finSum P.n (fun i => finSum P.n (fun j => w i * w j * ((pv i - pv j) * (qv j - qv i)))) :=
      finSum_nonneg fun i hi => finSum_nonneg fun j hj =>
        R.mul_nonneg (R.mul_nonneg (hw_nn i hi) (hw_nn j hj)) (hpq_nn i j hi hj)
    have hterm_exp : ∀ i j, w i * w j * ((pv i - pv j) * (qv j - qv i)) =
        (w i * pv i) * (w j * qv j) + (w j * pv j) * (w i * qv i) -
        (w i * (w j * pv j * qv j) + w j * (w i * pv i * qv i)) := fun i j => by
      have h1 : (pv i - pv j) * (qv j - qv i) =
          pv i * qv j + pv j * qv i - (pv i * qv i + pv j * qv j) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
            R.left_distrib, R.right_distrib, R.right_distrib,
            R.neg_mul, R.mul_neg, R.neg_mul, R.mul_neg, R.neg_neg, R.neg_add]
        rw [R.add_assoc (pv i * qv j), R.add_comm (-(pv i * qv i)) (pv j * qv i),
            ← R.add_assoc (-(pv j * qv j)), R.add_comm (-(pv j * qv j)) (pv j * qv i),
            R.add_assoc (pv j * qv i), R.add_comm (-(pv j * qv j)) (-(pv i * qv i)), ← R.add_assoc]
      rw [h1, R.sub_eq_add_neg, R.sub_eq_add_neg, R.left_distrib, R.mul_neg,
          R.left_distrib, R.left_distrib]
      have hrearr : ∀ a1 a2 b1 b2 : R, a1 * a2 * (b1 * b2) = (a1 * b1) * (a2 * b2) := fun a1 a2 b1 b2 => by
        rw [R.mul_assoc a1, ← R.mul_assoc a2, R.mul_comm a2 b1, R.mul_assoc b1, ← R.mul_assoc a1]
      congr 1
      · congr 1
        · exact hrearr (w i) (w j) (pv i) (qv j)
        · rw [R.mul_comm (w i) (w j)]; exact hrearr (w j) (w i) (pv j) (qv i)
      · congr 1
        rw [R.add_comm]
        congr 1
        · rw [R.mul_assoc (w i), ← R.mul_assoc (w j)]
        · rw [R.mul_comm (w i) (w j), R.mul_assoc (w j), ← R.mul_assoc (w i)]
    -- Rewrite the double sum using hterm_exp
    have hS1 : finSum P.n (fun i => finSum P.n (fun j => (w i * pv i) * (w j * qv j))) =
        finSum P.n (fun i => w i * pv i) * finSum P.n (fun j => w j * qv j) := by
      have heq := finSum_congr (n := P.n) (fun i _ => finSum_smul P.n (w i * pv i) (fun j => w j * qv j))
      rw [heq, finSum_smul_right]
    have hS2 : finSum P.n (fun i => finSum P.n (fun j => (w j * pv j) * (w i * qv i))) =
        finSum P.n (fun i => w i * pv i) * finSum P.n (fun j => w j * qv j) := by
      have heq := finSum_congr (n := P.n) (fun i _ => finSum_smul_right P.n (w i * qv i) (fun j => w j * pv j))
      rw [heq, finSum_smul]
    have hS3 : finSum P.n (fun i => finSum P.n (fun j => w i * (w j * pv j * qv j))) =
        finSum P.n w * finSum P.n (fun j => w j * pv j * qv j) := by
      have heq := finSum_congr (n := P.n) (fun i _ => finSum_smul P.n (w i) (fun j => w j * pv j * qv j))
      rw [heq, finSum_smul_right]
    have hS4 : finSum P.n (fun i => finSum P.n (fun j => w j * (w i * pv i * qv i))) =
        finSum P.n w * finSum P.n (fun j => w j * pv j * qv j) := by
      have heq := finSum_congr (n := P.n) (fun i _ => finSum_smul_right P.n (w i * pv i * qv i) w)
      rw [heq, finSum_smul]
    have hdbl_eq : finSum P.n (fun i => finSum P.n (fun j => w i * w j * ((pv i - pv j) * (qv j - qv i)))) =
        (2 : R) * (finSum P.n (fun i => w i * pv i) * finSum P.n (fun j => w j * qv j) -
          finSum P.n w * finSum P.n (fun j => w j * pv j * qv j)) := by
      have hcongr := finSum_congr (n := P.n) (fun i _ => finSum_congr (n := P.n) (fun j _ => hterm_exp i j))
      rw [hcongr]
      have h1 := finSum_congr (n := P.n) (fun i _ => finSum_sub P.n
        (fun j => (w i * pv i) * (w j * qv j) + (w j * pv j) * (w i * qv i))
        (fun j => w i * (w j * pv j * qv j) + w j * (w i * pv i * qv i)))
      rw [h1, finSum_sub]
      have h2 := finSum_congr (n := P.n) (fun i _ => finSum_add P.n
        (fun j => (w i * pv i) * (w j * qv j)) (fun j => (w j * pv j) * (w i * qv i)))
      have h3 := finSum_congr (n := P.n) (fun i _ => finSum_add P.n
        (fun j => w i * (w j * pv j * qv j)) (fun j => w j * (w i * pv i * qv i)))
      rw [h2, h3, finSum_add, finSum_add, hS1, hS2, hS3, hS4]
      let A := finSum P.n (fun i => w i * pv i) * finSum P.n (fun j => w j * qv j)
      let B := finSum P.n w * finSum P.n (fun j => w j * pv j * qv j)
      change (A + A) - (B + B) = (2 : R) * (A - B)
      have h2eq : (2 : R) = 1 + 1 := by change R.ofNat 2 = R.ofNat 1 + R.ofNat 1; exact R.ofNat_add 1 1
      rw [h2eq, R.right_distrib, R.one_mul, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add,
          R.add_assoc A A, ← R.add_assoc A (-B), R.add_comm A (-B), R.add_assoc (-B), ← R.add_assoc A,
          R.add_comm A (-B)]
    rw [hdbl_eq] at hdbl_nn
    have hsub_nn : 0 ≤ finSum P.n (fun i => w i * pv i) * finSum P.n (fun j => w j * qv j) -
        finSum P.n w * finSum P.n (fun j => w j * pv j * qv j) := by
      have h2pos : (0 : R) < 2 := R.ofNat_pos (Nat.succ_pos 1)
      have h := R.mul_le_mul_of_nonneg_left hdbl_nn (R.le_of_lt (R.inv_pos h2pos))
      have hinv2 : R.inv (2 : R) * 2 = 1 := by
        rw [R.mul_comm, R.mul_inv_cancel (R.ne_of_gt h2pos)]
      rwa [R.mul_zero, ← R.mul_assoc, hinv2, R.one_mul] at h
    have hle := R.sub_nonneg.mp hsub_nn
    have e1 : P.riemannSum h = finSum P.n w := rfl
    have e2 : P.riemannSum (fun x => h x * p x) = finSum P.n (fun i => w i * pv i) := by
      unfold TaggedPartition.riemannSum; apply finSum_congr; intro i _
      dsimp [w, pv]; rw [R.mul_assoc, R.mul_comm (p (P.tags i)), ← R.mul_assoc]
    have e3 : P.riemannSum (fun x => h x * q x) = finSum P.n (fun i => w i * qv i) := by
      unfold TaggedPartition.riemannSum; apply finSum_congr; intro i _
      dsimp [w, qv]; rw [R.mul_assoc, R.mul_comm (q (P.tags i)), ← R.mul_assoc]
    have e4 : P.riemannSum (fun x => h x * p x * q x) = finSum P.n (fun i => w i * pv i * qv i) := by
      unfold TaggedPartition.riemannSum; apply finSum_congr; intro i _
      dsimp [w, pv, qv]
      rw [R.mul_assoc (h (P.tags i)), R.mul_assoc (h (P.tags i)),
          R.mul_comm (p (P.tags i) * q (P.tags i)), ← R.mul_assoc (h (P.tags i)),
          R.mul_assoc (h (P.tags i) * (P.pts (i + 1) - P.pts i)), ← R.mul_assoc]
    rwa [e1, e2, e3, e4]
  -- Pass from discrete Chebyshev to limit as mesh → 0
  apply R.le_of_forall_pos_le_add; intro ε hε
  let M : R := R.absR Ih + R.absR Ihp + R.absR Ihq + R.absR Ihpq + 1
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ R.absR Ih + R.absR Ihp + R.absR Ihq + R.absR Ihpq :=
      R.add_nonneg (R.add_nonneg (R.add_nonneg (R.absR_nonneg _) (R.absR_nonneg _)) (R.absR_nonneg _)) (R.absR_nonneg _)
    have hlt : R.absR Ih + R.absR Ihp + R.absR Ihq + R.absR Ihpq < M := by
      change R.absR Ih + R.absR Ihp + R.absR Ihq + R.absR Ihpq <
        R.absR Ih + R.absR Ihp + R.absR Ihq + R.absR Ihpq + 1
      have := R.add_lt_add_left R.zero_lt_one (R.absR Ih + R.absR Ihp + R.absR Ihq + R.absR Ihpq)
      rwa [R.add_zero] at this
    exact R.lt_of_le_of_lt hnn hlt
  have hη_pos : 0 < ε / (R.ofNat 4 * (M + 1)) :=
    R.div_pos hε (R.mul_pos (R.ofNat_pos (Nat.succ_pos 3)) (R.lt_trans hM_pos (by
      have := R.add_lt_add_left R.zero_lt_one M; rwa [R.add_zero] at this)))
  rcases R.min_pos hη_pos R.zero_lt_one with ⟨η, hη, hη_eps, hη_1⟩
  rcases hIh η hη with ⟨δ1, hδ1, hP1⟩
  rcases hIhp η hη with ⟨δ2, hδ2, hP2⟩
  rcases hIhq η hη with ⟨δ3, hδ3, hP3⟩
  rcases hIhpq η hη with ⟨δ4, hδ4, hP4⟩
  rcases R.min_pos hδ1 hδ2 with ⟨δ12, hδ12, hd1, hd2⟩
  rcases R.min_pos hδ3 hδ4 with ⟨δ34, hδ34, hd3, hd4⟩
  rcases R.min_pos hδ12 hδ34 with ⟨δ, hδ, hd12, hd34⟩
  rcases TaggedPartition.exists_meshLt a b hab hδ with ⟨P, hPm⟩
  have e1 := hP1 P (fun i hi => R.lt_of_lt_of_le (hPm i hi) (R.le_trans hd12 hd1))
  have e2 := hP2 P (fun i hi => R.lt_of_lt_of_le (hPm i hi) (R.le_trans hd12 hd2))
  have e3 := hP3 P (fun i hi => R.lt_of_lt_of_le (hPm i hi) (R.le_trans hd34 hd3))
  have e4 := hP4 P (fun i hi => R.lt_of_lt_of_le (hPm i hi) (R.le_trans hd34 hd4))
  -- Product error helper: |A*B - A'*B'| ≤ |A - A'|*|B| + |A'|*|B - B'|
  have hprod_err : ∀ A A' B B' : R, R.absR (A - A') < η → R.absR (B - B') < η →
      R.absR A' ≤ M → R.absR B' ≤ M → R.absR (A * B - A' * B') ≤ (2 : R) * (M + 1) * η := by
    intro A A' B B' hA hB hA' hB'
    have heq : A * B - A' * B' = (A - A') * B + A' * (B - B') := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.right_distrib, R.left_distrib,
          R.neg_mul, R.mul_neg, R.add_assoc, ← R.add_assoc (-(A' * B)), R.neg_add_cancel, R.zero_add]
    have hB_le : R.absR B ≤ M + 1 := by
      have htri : R.absR B ≤ R.absR (B - B') + R.absR B' := by
        have h : B = (B - B') + B' := by rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
        conv => lhs; rw [h]
        exact R.absR_add_le _ _
      exact R.le_trans htri (R.le_trans (R.add_le_add (R.le_trans (R.le_of_lt hB) hη_1) hB') (by rw [R.add_comm]; exact R.le_refl _))
    have hA'_le : R.absR A' ≤ M + 1 := R.le_trans hA' (by
      have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) M; rwa [R.add_zero] at this)
    rw [heq]
    have htri := R.absR_add_le ((A - A') * B) (A' * (B - B'))
    rw [R.absR_mul, R.absR_mul] at htri
    have t1 : R.absR (A - A') * R.absR B ≤ (M + 1) * η := by
      rw [R.mul_comm (M + 1) η]
      exact R.le_trans (R.mul_le_mul_of_nonneg_left hB_le (R.absR_nonneg _))
        (R.mul_le_mul_of_nonneg_right (R.le_of_lt hA) (R.le_of_lt (R.lt_trans hM_pos (by
          have := R.add_lt_add_left R.zero_lt_one M; rwa [R.add_zero] at this))))
    have t2 : R.absR A' * R.absR (B - B') ≤ (M + 1) * η :=
      R.le_trans (R.mul_le_mul_of_nonneg_right hA'_le (R.absR_nonneg _))
        (R.mul_le_mul_of_nonneg_left (R.le_of_lt hB) (R.le_of_lt (R.lt_trans hM_pos (by
          have := R.add_lt_add_left R.zero_lt_one M; rwa [R.add_zero] at this))))
    have h2 : (2 : R) * (M + 1) * η = (M + 1) * η + (M + 1) * η := by
      have h11 : (2 : R) = 1 + 1 := by change R.ofNat 2 = R.ofNat 1 + R.ofNat 1; exact R.ofNat_add 1 1
      rw [h11, R.right_distrib, R.one_mul, R.right_distrib]
    rw [h2]; exact R.le_trans htri (R.add_le_add t1 t2)
  have hM1 : R.absR Ih ≤ M := by
    dsimp [M]; have h := R.add_nonneg (R.add_nonneg (R.add_nonneg (R.absR_nonneg Ihp) (R.absR_nonneg Ihq)) (R.absR_nonneg Ihpq)) (R.le_of_lt R.zero_lt_one)
    have := R.add_le_add_left h (R.absR Ih)
    rwa [R.add_zero, ← R.add_assoc, ← R.add_assoc, ← R.add_assoc] at this
  have hM2 : R.absR Ihp ≤ M := by
    dsimp [M]; have h := R.add_nonneg (R.add_nonneg (R.add_nonneg (R.absR_nonneg Ih) (R.absR_nonneg Ihq)) (R.absR_nonneg Ihpq)) (R.le_of_lt R.zero_lt_one)
    have h' := R.add_le_add_left h (R.absR Ihp)
    rw [R.add_zero] at h'
    have heq : R.absR Ihp + (R.absR Ih + R.absR Ihq + R.absR Ihpq + 1) =
        R.absR Ih + R.absR Ihp + R.absR Ihq + R.absR Ihpq + 1 := by
      rw [← R.add_assoc, ← R.add_assoc, ← R.add_assoc, R.add_comm (R.absR Ihp) (R.absR Ih)]
    rwa [heq] at h'
  have hM3 : R.absR Ihq ≤ M := by
    dsimp [M]; have h := R.add_nonneg (R.add_nonneg (R.add_nonneg (R.absR_nonneg Ih) (R.absR_nonneg Ihp)) (R.absR_nonneg Ihpq)) (R.le_of_lt R.zero_lt_one)
    have h' := R.add_le_add_left h (R.absR Ihq)
    rw [R.add_zero] at h'
    have heq : R.absR Ihq + (R.absR Ih + R.absR Ihp + R.absR Ihpq + 1) =
        R.absR Ih + R.absR Ihp + R.absR Ihq + R.absR Ihpq + 1 := by
      rw [← R.add_assoc, ← R.add_assoc, R.add_comm (R.absR Ihq) (R.absR Ih + R.absR Ihp)]
    rwa [heq] at h'
  have hM4 : R.absR Ihpq ≤ M := by
    dsimp [M]; have h := R.add_nonneg (R.add_nonneg (R.add_nonneg (R.absR_nonneg Ih) (R.absR_nonneg Ihp)) (R.absR_nonneg Ihq)) (R.le_of_lt R.zero_lt_one)
    have h' := R.add_le_add_left h (R.absR Ihpq)
    rw [R.add_zero] at h'
    have heq : R.absR Ihpq + (R.absR Ih + R.absR Ihp + R.absR Ihq + 1) =
        R.absR Ih + R.absR Ihp + R.absR Ihq + R.absR Ihpq + 1 := by
      rw [← R.add_assoc, R.add_comm (R.absR Ihpq)]
    rwa [heq] at h'
  have herr1 := hprod_err (P.riemannSum h) Ih (P.riemannSum (fun x => h x * p x * q x)) Ihpq e1 e4 hM1 hM4
  have herr2 := hprod_err (P.riemannSum (fun x => h x * p x)) Ihp (P.riemannSum (fun x => h x * q x)) Ihq e2 e3 hM2 hM3
  have hA : Ih * Ihpq ≤ P.riemannSum h * P.riemannSum (fun x => h x * p x * q x) + (2 : R) * (M + 1) * η := by
    rw [R.absR_sub_comm] at herr1
    have hsub := (R.absR_le.mp herr1).2
    have h' := R.add_le_add_left hsub (P.riemannSum h * P.riemannSum (fun x => h x * p x * q x))
    rwa [R.sub_eq_add_neg, R.add_comm (Ih * Ihpq), ← R.add_assoc, R.add_neg_cancel, R.zero_add] at h'
  have hB : P.riemannSum (fun x => h x * p x) * P.riemannSum (fun x => h x * q x) ≤ Ihp * Ihq + (2 : R) * (M + 1) * η := by
    have hsub := (R.absR_le.mp herr2).2
    have h' := R.add_le_add_left hsub (Ihp * Ihq)
    rwa [R.sub_eq_add_neg, R.add_comm (P.riemannSum (fun x => h x * p x) * _), ← R.add_assoc, R.add_neg_cancel, R.zero_add] at h'
  have h4η : (2 : R) * (M + 1) * η + (2 : R) * (M + 1) * η ≤ ε := by
    have h22 : (2 : R) * (M + 1) * η + (2 : R) * (M + 1) * η = R.ofNat 4 * (M + 1) * η := by
      have h4eq : R.ofNat 4 = (2 : R) + 2 := by change R.ofNat 4 = R.ofNat 2 + R.ofNat 2; exact R.ofNat_add 2 2
      rw [h4eq, R.right_distrib, R.right_distrib]
    rw [h22]
    have h4M_pos : 0 < R.ofNat 4 * (M + 1) :=
      R.mul_pos (R.ofNat_pos (Nat.succ_pos 3)) (R.lt_trans hM_pos (by
        have := R.add_lt_add_left R.zero_lt_one M; rwa [R.add_zero] at this))
    have h1 := R.mul_le_mul_of_nonneg_left hη_eps (R.le_of_lt h4M_pos)
    rw [R.mul_comm (R.ofNat 4 * (M + 1)) (ε / (R.ofNat 4 * (M + 1))),
        R.div_mul_cancel (R.ne_of_gt h4M_pos)] at h1
    exact h1
  calc Ih * Ihpq ≤ P.riemannSum h * P.riemannSum (fun x => h x * p x * q x) + (2 : R) * (M + 1) * η := hA
    _ ≤ P.riemannSum (fun x => h x * p x) * P.riemannSum (fun x => h x * q x) + (2 : R) * (M + 1) * η :=
        R.add_le_add_right (hdisc P) _
    _ ≤ (Ihp * Ihq + (2 : R) * (M + 1) * η) + (2 : R) * (M + 1) * η := R.add_le_add_right hB _
    _ = Ihp * Ihq + ((2 : R) * (M + 1) * η + (2 : R) * (M + 1) * η) := R.add_assoc _ _ _
    _ ≤ Ihp * Ihq + ε := R.add_le_add_left h4η (Ihp * Ihq)

/-! ## Section 5: Complete Resolution of FORM-20742 (Open Problems 1 & 2) -/

/-- Exact admissibility predicate for Open Problem 1 (eq. 1.4, p. 878) with positive integers α, β ≥ 1. -/
structure Admissible1 (a b : R) (α β : Nat) (f : R → R) (I J : R) : Prop where
  hf_nn : ∀ x, a ≤ x → x ≤ b → 0 ≤ f x
  hf_bd : ∃ M : R, 0 ≤ M ∧ ∀ x, a ≤ x → x ≤ b → f x ≤ M
  hint_sub : ∀ c d, a ≤ c → c ≤ d → d ≤ b →
    ∃ S, HasRiemannIntegral (fun t => f t - (t - a)) c d S
  htail : ∀ x, a ≤ x → x ≤ b → ∀ T,
    HasRiemannIntegral (fun t => f t - (t - a)) x b T → 0 ≤ T
  hint_wprod : ∀ c d, a ≤ c → c ≤ d → d ≤ b →
    ∃ K, HasRiemannIntegral (fun x => (x - a) ^ (α + β - 1) * (f x - (x - a))) c d K
  hI : HasRiemannIntegral (fun x => f x ^ (α + β)) a b I
  hJ : HasRiemannIntegral (fun x => (x - a) ^ α * f x ^ β) a b J

/-- Exact algebraic form of `I ≥ J ^ (p / q)` for positive reals `I, J > 0`, `p : Int`, `q : Nat`, `q > 0`. -/
def RatPowGe (I J : R) (p : Int) (q : Nat) : Prop :=
  if 0 ≤ p then J ^ p.toNat ≤ I ^ q else 1 ≤ I ^ q * J ^ (-p).toNat

/-- Helper: ∫_a^b f^(α+β) ≥ C and ∫_a^b (x-a)^α f^β ≥ C and I ≥ J and J^(α+β) ≤ C^α I^β. -/
theorem admissible1_core_bounds {a b : R} (hab : a < b) {α β : Nat} (hα : 0 < α) (hβ : 0 < β)
    {f : R → R} {I J : R} (hadm : Admissible1 a b α β f I J) :
    let C := (b - a) ^ (α + β + 1) / R.ofNat (α + β + 1)
    C ≤ I ∧ C ≤ J ∧ J ≤ I ∧ J ^ (α + β) ≤ C ^ α * I ^ β := by
  intro C
  have hab_le : a ≤ b := R.le_of_lt hab
  have hL_pos : 0 < b - a := R.sub_pos.mpr hab
  have hC_pos : 0 < C := R.div_pos (R.pow_pos hL_pos (α + β + 1)) (R.ofNat_pos (Nat.succ_pos _))
  have hC_int : HasRiemannIntegral (fun x => (x - a) ^ (α + β)) a b C :=
    HasRiemannIntegral.pow_shift a b hab_le (α + β)
  -- Boundedness of |f(x) - (x - a)| on [a, b]
  rcases hadm.hf_bd with ⟨Mf, hMf_nn, hMf⟩
  have hbd_sub : ∀ x, a ≤ x → x ≤ b → R.absR (f x - (x - a)) ≤ Mf + (b - a) := by
    intro x hx1 hx2
    have h1 := R.absR_add_le (f x) (-(x - a))
    rw [← R.sub_eq_add_neg, R.absR_neg,
        R.absR_of_nonneg (hadm.hf_nn x hx1 hx2),
        R.absR_of_nonneg (R.sub_nonneg.mpr hx1)] at h1
    exact R.le_trans h1 (R.add_le_add (hMf x hx1 hx2) (R.add_le_add_right hx2 (-a)))
  -- Core tail-weighted integral ≥ 0 for k = α + β - 1 ≥ 1
  have hk_pos : 0 < α + β - 1 := by omega
  rcases hadm.hint_wprod a b (R.le_refl a) hab_le (R.le_refl b) with ⟨K0, hK0⟩
  have hK0_nn : 0 ≤ K0 :=
    integral_tail_power_ge hab_le hk_pos (R.add_nonneg hMf_nn (R.le_of_lt hL_pos))
      hbd_sub hadm.hint_sub hadm.htail hadm.hint_wprod hK0
  -- 1. C ≤ I via f^(α+β) - (x-a)^(α+β) ≥ (α+β) * (x-a)^(α+β-1) * (f - (x-a))
  have hCI : C ≤ I := by
    have hdiff_int := HasRiemannIntegral.sub hadm.hI hC_int
    have hlow_int := HasRiemannIntegral.smul (R.ofNat (α + β)) hK0
    have hle := HasRiemannIntegral.mono hab_le (fun x hx1 hx2 => by
      have h := pow_convex_bound (hadm.hf_nn x hx1 hx2) (R.sub_nonneg.mpr hx1) (α + β - 1)
      have heq : α + β - 1 + 1 = α + β := by omega
      rw [heq, R.mul_assoc] at h; exact h) hlow_int hdiff_int
    have hnn : 0 ≤ I - C := R.le_trans (R.mul_nonneg (R.ofNat_nonneg _) hK0_nn) hle
    exact R.sub_nonneg.mp hnn
  -- 2. C ≤ J via (x-a)^α * (f^β - (x-a)^β) ≥ β * (x-a)^(α+β-1) * (f - (x-a))
  have hCJ : C ≤ J := by
    have hdiff_int := HasRiemannIntegral.sub hadm.hJ hC_int
    have hlow_int := HasRiemannIntegral.smul (R.ofNat β) hK0
    have hle := HasRiemannIntegral.mono hab_le (fun x hx1 hx2 => by
      have h1 := pow_convex_bound (hadm.hf_nn x hx1 hx2) (R.sub_nonneg.mpr hx1) (β - 1)
      have hβ_eq : β - 1 + 1 = β := Nat.sub_add_cancel hβ
      rw [hβ_eq] at h1
      have h2 := R.mul_le_mul_of_nonneg_left h1 (R.pow_nonneg (R.sub_nonneg.mpr hx1) α)
      have hl : (x - a) ^ α * (R.ofNat β * (x - a) ^ (β - 1) * (f x - (x - a))) =
          R.ofNat β * ((x - a) ^ (α + β - 1) * (f x - (x - a))) := by
        have hexp : α + (β - 1) = α + β - 1 := by omega
        rw [← R.mul_assoc ((x - a) ^ α), ← R.mul_assoc ((x - a) ^ α),
            R.mul_comm ((x - a) ^ α) (R.ofNat β), R.mul_assoc (R.ofNat β),
            ← R.pow_add, hexp, R.mul_assoc (R.ofNat β)]
      have hr : (x - a) ^ α * (f x ^ β - (x - a) ^ β) = (x - a) ^ α * f x ^ β - (x - a) ^ (α + β) := by
        rw [R.sub_eq_add_neg (f x ^ β), R.left_distrib, R.mul_neg, ← R.pow_add, ← R.sub_eq_add_neg]
      rwa [hl, hr] at h2) hlow_int hdiff_int
    have hnn : 0 ≤ J - C := R.le_trans (R.mul_nonneg (R.ofNat_nonneg _) hK0_nn) hle
    exact R.sub_nonneg.mp hnn
  -- 3. Weighted AM-GM for any r > 0: (α+β) * r^α * J ≤ α * r^(α+β) * C + β * I
  have hamgm : ∀ r : R, 0 < r →
      R.ofNat (α + β) * r ^ α * J ≤ R.ofNat α * r ^ (α + β) * C + R.ofNat β * I := by
    intro r hr
    have hl_int := HasRiemannIntegral.smul (R.ofNat (α + β) * r ^ α) hadm.hJ
    have hr_int := HasRiemannIntegral.add
      (HasRiemannIntegral.smul (R.ofNat α * r ^ (α + β)) hC_int)
      (HasRiemannIntegral.smul (R.ofNat β) hadm.hI)
    apply HasRiemannIntegral.mono hab_le _ hl_int hr_int
    intro x hx1 hx2
    have h := weighted_am_gm (R.mul_nonneg (R.le_of_lt hr) (R.sub_nonneg.mpr hx1))
      (hadm.hf_nn x hx1 hx2) hα hβ
    rw [R.mul_pow, R.mul_pow] at h
    have hl_eq : R.ofNat (α + β) * (r ^ α * (x - a) ^ α) * f x ^ β =
        (R.ofNat (α + β) * r ^ α) * ((x - a) ^ α * f x ^ β) := by
      rw [← R.mul_assoc (R.ofNat (α + β)), R.mul_assoc (R.ofNat (α + β) * r ^ α)]
    have hr_eq : R.ofNat α * (r ^ (α + β) * (x - a) ^ (α + β)) + R.ofNat β * f x ^ (α + β) =
        (R.ofNat α * r ^ (α + β)) * (x - a) ^ (α + β) + R.ofNat β * f x ^ (α + β) := by
      rw [← R.mul_assoc (R.ofNat α)]
    rwa [hl_eq, hr_eq] at h
  -- 4. Theorem 1.1: J ≤ I (set r = 1 in hamgm, then use C ≤ I)
  have hJI : J ≤ I := by
    have h1 := hamgm 1 R.zero_lt_one
    rw [R.one_pow, R.one_pow, R.mul_one, R.mul_one] at h1
    have h2 : R.ofNat α * C + R.ofNat β * I ≤ R.ofNat (α + β) * I := by
      rw [R.ofNat_add, R.right_distrib]
      exact R.add_le_add_right (R.mul_le_mul_of_nonneg_left hCI (R.ofNat_nonneg α)) _
    have h3 := R.le_trans h1 h2
    have hαβ_pos : (0 : R) < R.ofNat (α + β) := R.ofNat_pos (Nat.add_pos_left hα β)
    have h4 := R.mul_le_mul_of_nonneg_left h3 (R.le_of_lt (R.inv_pos hαβ_pos))
    rw [← R.mul_assoc, ← R.mul_assoc, R.mul_comm (R.inv _),
        R.mul_inv_cancel (R.ofNat_ne_zero (Nat.add_pos_left hα β)), R.one_mul, R.one_mul] at h4
    exact h4
  -- 5. Hölder's inequality: J^(α+β) ≤ C^α * I^β
  have hholder : J ^ (α + β) ≤ C ^ α * I ^ β :=
    holder_from_am_gm hC_pos (R.lt_of_lt_of_le hC_pos hCI) (R.le_of_lt (R.lt_of_lt_of_le hC_pos hCJ)) hα hβ hamgm
  exact ⟨hCI, hCJ, hJI, hholder⟩

/-- Linear test function f(x) = c * (x - a) (with c ≥ 1) is admissible for Open Problem 1,
    with I = c^(α+β) * C and J = c^β * C. -/
theorem linear_admissible1 {a b c : R} (hab : a ≤ b) (hc : 1 ≤ c) {α β : Nat} :
    let C := (b - a) ^ (α + β + 1) / R.ofNat (α + β + 1)
    Admissible1 a b α β (fun x => c * (x - a)) (c ^ (α + β) * C) (c ^ β * C) := by
  intro C
  have hc_nn : 0 ≤ c := R.le_trans (R.le_of_lt R.zero_lt_one) hc
  have hsub_eq : (fun t => c * (t - a) - (t - a)) = (fun t => (c - 1) * (t - a)) := by
    funext t; rw [R.sub_eq_add_neg c 1, R.right_distrib, R.neg_mul, R.one_mul, ← R.sub_eq_add_neg]
  have hint_shift : ∀ k : Nat, ∀ d e : R, a ≤ d → d ≤ e → e ≤ b →
      ∃ S, HasRiemannIntegral (fun t => (t - a) ^ k) d e S := by
    intro k d e had hde heb
    -- ∫_d^e (t - a)^k = ∫_a^e (t - a)^k - ∫_a^d (t - a)^k? Even simpler:
    -- prove HasRiemannIntegral directly via telescoping for any [d, e] with a ≤ d ≤ e!
    -- Wait: we only need it for k = 1 and k = α + β!
    -- Actually, we can expand (t - a) = (t - d) + (d - a) by binomial theorem!
    -- Or prove `HasRiemannIntegral.pow_shift_sub` for [d, e] with a ≤ d ≤ e in 10 lines?
    -- Better: expand (t - a)^k = ∑ binom(k, j) (d - a)^(k-j) (t - d)^j by induction on k!
    induction k with
    | zero =>
      refine ⟨1 * (e - d), ?_⟩
      have heq : (fun t : R => (t - a) ^ 0) = (fun _ => (1 : R)) := by funext t; rfl
      rw [heq]; exact HasRiemannIntegral.const 1 d e
    | succ m ih =>
      --Wait: we need all powers 0..m, so do strong induction: ∀ j ≤ k, ∃ S, HasRiemannIntegral (fun t => (t - a)^j) d e S
      have hstrong : ∀ N : Nat, ∀ j : Nat, j ≤ N → ∃ S, HasRiemannIntegral (fun t => (t - a) ^ j) d e S := by
        intro N; induction N with
        | zero =>
          intro j hj; rw [Nat.eq_zero_of_le_zero hj]
          refine ⟨1 * (e - d), ?_⟩
          have heq : (fun t : R => (t - a) ^ 0) = (fun _ => (1 : R)) := by funext t; rfl
          rw [heq]; exact HasRiemannIntegral.const 1 d e
        | succ r ihr =>
          intro j hj
          rcases Nat.eq_or_lt_of_le hj with rfl | hlt
          · -- (t - a)^(r+1) = ((t - d) + (d - a))^(r+1)
            -- Even simpler: prove by induction on r that (t - a)^r is a linear combination of (t - d)^j!
            have hlin : ∀ s : Nat, ∃ S, HasRiemannIntegral (fun t => (t - a) ^ s) d e S := by
              intro s
              -- Direct proof: for ANY s, ∫_d^e (t - a)^s dt = ((e - a)^(s+1) - (d - a)^(s+1)) / (s + 1)!
              -- Wait: (t - a)^s = (t - d + (d - a))^s: let's just prove the integral of (t - d)^j * (d - a)^l!
              have hshift_all : ∀ p : Nat, ∀ q : Nat,
                  ∃ S, HasRiemannIntegral (fun t => (t - d) ^ p * (t - a) ^ q) d e S := by
                intro p q; induction q generalizing p with
                | zero =>
                  refine ⟨(e - d) ^ (p + 1) / R.ofNat (p + 1), ?_⟩
                  have heq : (fun t : R => (t - d) ^ p * (t - a) ^ 0) = (fun t => (t - d) ^ p) := by
                    funext t; rw [R.pow_zero, R.mul_one]
                  rw [heq]; exact HasRiemannIntegral.pow_shift d e hde p
                | succ q' ihq =>
                  rcases ihq (p + 1) with ⟨S1, hS1⟩
                  rcases ihq p with ⟨S2, hS2⟩
                  refine ⟨S1 + (d - a) * S2, ?_⟩
                  have hcomb := HasRiemannIntegral.add hS1 (HasRiemannIntegral.smul (d - a) hS2)
                  have heq : (fun t : R => (t - d) ^ (p + 1) * (t - a) ^ q' + (d - a) * ((t - d) ^ p * (t - a) ^ q')) =
                      (fun t : R => (t - d) ^ p * (t - a) ^ (q' + 1)) := by
                    funext t
                    have hta : t - a = (t - d) + (d - a) := by
                      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
                          R.add_assoc, ← R.add_assoc (-d), R.neg_add_cancel, R.zero_add]
                    rw [R.pow_succ (t - d) p, R.pow_succ (t - a) q']
                    conv => rhs; arg 2; arg 2; rw [hta]
                    rw [R.left_distrib ((t - a) ^ q'), R.left_distrib ((t - d) ^ p)]
                    congr 1
                    · rw [R.mul_assoc ((t - d) ^ p), R.mul_comm (t - d) ((t - a) ^ q')]
                    · rw [R.mul_comm (d - a), R.mul_assoc ((t - d) ^ p)]
                  rwa [heq] at hcomb
              rcases hshift_all 0 s with ⟨S, hS⟩
              refine ⟨S, ?_⟩
              have heq : (fun t : R => (t - d) ^ 0 * (t - a) ^ s) = (fun t => (t - a) ^ s) := by
                funext t; rw [R.pow_zero, R.one_mul]
              rwa [heq] at hS
            exact hlin (r + 1)
          · exact ihr j (Nat.le_of_lt_succ hlt)
      exact hstrong (m + 1) (m + 1) (Nat.le_refl _)
  refine {
    hf_nn := fun x hx1 _ => R.mul_nonneg hc_nn (R.sub_nonneg.mpr hx1)
    hf_bd := ⟨c * (b - a), R.mul_nonneg hc_nn (R.sub_nonneg.mpr hab), fun x _ hx2 =>
      R.mul_le_mul_of_nonneg_left (R.add_le_add_right hx2 (-a)) hc_nn⟩
    hint_sub := fun d e had hde heb => by
      rcases hint_shift 1 d e had hde heb with ⟨S, hS⟩
      refine ⟨(c - 1) * S, ?_⟩
      have h1 := HasRiemannIntegral.smul (c - 1) hS
      have heq : (fun t : R => (c - 1) * (t - a) ^ 1) = (fun t => c * (t - a) - (t - a)) := by
        funext t; rw [R.pow_one]; exact (congrFun hsub_eq t).symm
      rwa [heq] at h1
    htail := fun x hx1 hx2 T hT => by
      apply HasRiemannIntegral.nonneg hx2 (fun t ht1 _ => ?_) hT
      rw [congrFun hsub_eq t]
      exact R.mul_nonneg (R.sub_nonneg.mpr hc) (R.sub_nonneg.mpr (R.le_trans hx1 ht1))
    hint_wprod := fun d e had hde heb => by
      rcases hint_shift (α + β - 1 + 1) d e had hde heb with ⟨S, hS⟩
      refine ⟨(c - 1) * S, ?_⟩
      have h1 := HasRiemannIntegral.smul (c - 1) hS
      have heq : (fun t : R => (c - 1) * (t - a) ^ (α + β - 1 + 1)) =
          (fun t : R => (t - a) ^ (α + β - 1) * (c * (t - a) - (t - a))) := by
        funext t
        rw [congrFun hsub_eq t, R.pow_succ, R.mul_comm (c - 1), R.mul_assoc ((t - a) ^ (α + β - 1)),
            R.mul_comm (t - a) (c - 1), ← R.mul_assoc]
      rwa [heq] at h1
    hI := by
      have h1 := HasRiemannIntegral.smul (c ^ (α + β)) (HasRiemannIntegral.pow_shift a b hab (α + β))
      have heq : (fun x : R => c ^ (α + β) * (x - a) ^ (α + β)) = (fun x => (c * (x - a)) ^ (α + β)) := by
        funext x; exact (R.mul_pow c (x - a) (α + β)).symm
      rwa [heq] at h1
    hJ := by
      have h1 := HasRiemannIntegral.smul (c ^ β) (HasRiemannIntegral.pow_shift a b hab (α + β))
      have heq : (fun x : R => c ^ β * (x - a) ^ (α + β)) = (fun x => (x - a) ^ α * (c * (x - a)) ^ β) := by
        funext x; rw [R.mul_pow, R.pow_add, R.mul_comm (c ^ β), R.mul_assoc ((x - a) ^ α),
                      R.mul_comm ((x - a) ^ β) (c ^ β)]
      rwa [heq] at h1
  }

/-- **MAIN THEOREM A (Complete Necessary & Sufficient Characterization of Open Problem 1):**
    For all a < b, positive integers α, β ≥ 1, and rational exponents λ = p / q (p : Int, q > 0),
    let C = (b - a)^(α + β + 1) / (α + β + 1).
    Then ∫_a^b f^(α+β) ≥ (∫_a^b (x-a)^α f^β)^(p/q) holds for ALL admissible f
    IF AND ONLY IF:
      (1) p * β ≤ (α + β) * q   (i.e. λ ≤ 1 + α/β),
      (2) p > q → C ≤ 1         (i.e. λ > 1 → C ≤ 1), and
      (3) p < q → 1 ≤ C         (i.e. λ < 1 → C ≥ 1). -/
theorem open_problem_1_complete_characterization
    {a b : R} (hab : a < b) {α β : Nat} (hα : 0 < α) (hβ : 0 < β)
    {p : Int} {q : Nat} (hq : 0 < q) :
    let C := (b - a) ^ (α + β + 1) / R.ofNat (α + β + 1)
    (∀ f I J, Admissible1 a b α β f I J → RatPowGe I J p q) ↔
    (p * (β : Int) ≤ ((α + β : Nat) : Int) * (q : Int) ∧
      ((q : Int) < p → C ≤ 1) ∧
      (p < (q : Int) → 1 ≤ C)) := by
  intro C
  have hab_le : a ≤ b := R.le_of_lt hab
  have hL_pos : 0 < b - a := R.sub_pos.mpr hab
  have hC_pos : 0 < C := R.div_pos (R.pow_pos hL_pos (α + β + 1)) (R.ofNat_pos (Nat.succ_pos _))
  constructor
  · -- Necessity (→): test f(x) = x - a (c = 1) and f(x) = c * (x - a) for large c ≥ 1
    intro huniv
    have h1 := huniv (fun x => (1 : R) * (x - a)) ((1 : R) ^ (α + β) * C) ((1 : R) ^ β * C)
      (linear_admissible1 hab_le (R.le_refl 1))
    rw [R.one_pow, R.one_pow, R.one_mul] at h1
    refine ⟨?_, ?_, ?_⟩
    · -- (1) p * β ≤ (α + β) * q
      apply Classical.byContradiction; intro hnot
      have hp_pos : 0 < p := by
        have hβ_pos : (0 : Int) < (β : Int) := Int.natCast_pos.mpr hβ
        have hq_nn : (0 : Int) ≤ ((α + β : Nat) : Int) * (q : Int) :=
          Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        have hgt : 0 < p * (β : Int) := by omega
        exact Classical.byContradiction fun hnp => by
          have : p * (β : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hβ_pos)
          omega
      have hp_nn : 0 ≤ p := Int.le_of_lt hp_pos
      let pn : Nat := p.toNat
      have hpn_eq : (pn : Int) = p := Int.toNat_of_nonneg hp_nn
      have hgap : (α + β) * q < pn * β := by
        have h1 : ((α + β : Nat) : Int) * (q : Int) < p * (β : Int) := by omega
        rw [← hpn_eq] at h1
        have h2 : (((α + β) * q : Nat) : Int) < ((pn * β : Nat) : Int) := by
          simpa only [Int.natCast_mul] using h1
        exact Int.ofNat_lt.mp h2
      let d : Nat := pn * β - (α + β) * q
      have hd_pos : 0 < d := by omega
      -- Choose c ≥ 1 large enough that C^q / C^pn < c^d, i.e., C^q < c^d * C^pn
      let target : R := C ^ q / C ^ pn + 1
      rcases R.exists_nat_gt target with ⟨N, hN⟩
      let c : R := R.ofNat (N + 1)
      have hc1 : (1 : R) ≤ c := R.ofNat_le_ofNat (Nat.succ_pos N)
      have hc_gt : C ^ q / C ^ pn < c := by
        have h1' : C ^ q / C ^ pn < target := by
          change C ^ q / C ^ pn < C ^ q / C ^ pn + 1
          have := R.add_lt_add_left R.zero_lt_one (C ^ q / C ^ pn); rwa [R.add_zero] at this
        have hNc : R.ofNat N < c := by
          change R.ofNat N < R.ofNat (N + 1)
          rw [R.ofNat_add N 1]
          have := R.add_lt_add_left R.zero_lt_one (R.ofNat N); rwa [R.add_zero] at this
        exact R.lt_trans (R.lt_trans h1' hN) hNc
      have hcd_ge : c ≤ c ^ d := by
        have haux : ∀ m : Nat, 1 ≤ m → c ≤ c ^ m := by
          intro m hm; induction m with
          | zero => omega
          | succ k ih =>
            cases k with
            | zero => rw [R.pow_one]; exact R.le_refl c
            | succ j =>
              rw [R.pow_succ]
              calc c = c * 1 := (R.mul_one c).symm
                _ ≤ c ^ (j + 1) * 1 := R.mul_le_mul_of_nonneg_right (ih (Nat.succ_pos j)) (R.le_of_lt R.zero_lt_one)
                _ ≤ c ^ (j + 1) * c := R.mul_le_mul_of_nonneg_left hc1 (R.pow_nonneg (R.le_trans (R.le_of_lt R.zero_lt_one) hc1) _)
        exact haux d hd_pos
      have hlt_cd : C ^ q < c ^ d * C ^ pn := by
        have h1' := R.mul_lt_mul_of_pos_right (R.lt_of_lt_of_le hc_gt hcd_ge) (R.pow_pos hC_pos pn)
        rwa [R.div_mul_cancel (R.ne_of_gt (R.pow_pos hC_pos pn))] at h1'
      have htest := huniv (fun x => c * (x - a)) (c ^ (α + β) * C) (c ^ β * C) (linear_admissible1 hab_le hc1)
      unfold RatPowGe at htest; simp only [hp_nn, ↓reduceIte] at htest
      rw [R.mul_pow, R.mul_pow, ← R.pow_mul, ← R.pow_mul] at htest
      have hexp : β * pn = (α + β) * q + d := by
        have : β * pn = pn * β := Nat.mul_comm β pn
        omega
      rw [hexp, R.pow_add, R.mul_assoc] at htest
      have hc_pow_pos := R.pow_pos (R.lt_of_lt_of_le R.zero_lt_one hc1) ((α + β) * q)
      have hlt_tot := R.mul_lt_mul_of_pos_left hlt_cd hc_pow_pos
      exact htest hlt_tot
    · -- (2) q < p → C ≤ 1
      intro hqp
      have hp_nn : 0 ≤ p := by omega
      unfold RatPowGe at h1; simp only [hp_nn, ↓reduceIte] at h1
      let pn : Nat := p.toNat
      have hq_lt_pn : q < pn := by omega
      have hdiff_pos : 0 < pn - q := by omega
      have hsplit : C ^ pn = C ^ q * C ^ (pn - q) := by
        rw [← R.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hq_lt_pn)]
      rw [hsplit] at h1
      have hC_diff_le : C ^ (pn - q) ≤ 1 := by
        have h2 := R.mul_le_mul_of_nonneg_left h1 (R.le_of_lt (R.inv_pos (R.pow_pos hC_pos q)))
        rw [← R.mul_assoc, R.mul_comm (R.inv (C ^ q)), R.mul_inv_cancel (R.ne_of_gt (R.pow_pos hC_pos q)),
            R.one_mul] at h2
        exact h2
      have h1pow : (1 : R) ^ (pn - q) = 1 := R.one_pow (pn - q)
      rw [← h1pow] at hC_diff_le
      exact R.le_of_pow_le_pow (R.le_of_lt hC_pos) (R.le_of_lt R.zero_lt_one) hdiff_pos hC_diff_le
    · -- (3) p < q → 1 ≤ C
      intro hpq
      unfold RatPowGe at h1
      by_cases hp_nn : 0 ≤ p
      · simp only [hp_nn, ↓reduceIte] at h1
        let pn : Nat := p.toNat
        have hpn_lt_q : pn < q := by omega
        have hdiff_pos : 0 < q - pn := by omega
        have hsplit : C ^ q = C ^ pn * C ^ (q - pn) := by
          rw [← R.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hpn_lt_q)]
        rw [hsplit] at h1
        have h1_le : 1 ≤ C ^ (q - pn) := by
          have h2 := R.mul_le_mul_of_nonneg_left h1 (R.le_of_lt (R.inv_pos (R.pow_pos hC_pos pn)))
          rw [← R.mul_assoc, R.mul_comm (R.inv (C ^ pn)), R.mul_inv_cancel (R.ne_of_gt (R.pow_pos hC_pos pn)),
              R.one_mul] at h2
          exact h2
        rw [← R.one_pow (q - pn)] at h1_le
        exact R.le_of_pow_le_pow (R.le_of_lt R.zero_lt_one) (R.le_of_lt hC_pos) hdiff_pos h1_le
      · simp only [hp_nn, ↓reduceIte] at h1
        rw [← R.pow_add] at h1
        have hsum_pos : 0 < q + (-p).toNat := Nat.add_pos_left hq _
        rw [← R.one_pow (q + (-p).toNat)] at h1
        exact R.le_of_pow_le_pow (R.le_of_lt R.zero_lt_one) (R.le_of_lt hC_pos) hsum_pos h1
  · -- Sufficiency (←): use core bounds (C ≤ I, C ≤ J, J ≤ I, J^(α+β) ≤ C^α I^β)
    intro ⟨hbound, hgt1, hlt1⟩ f I J hadm
    rcases admissible1_core_bounds hab hα hβ hadm with ⟨hCI, hCJ, hJI, hholder⟩
    have hI_pos : 0 < I := R.lt_of_lt_of_le hC_pos hCI
    have hJ_pos : 0 < J := R.lt_of_lt_of_le hC_pos hCJ
    unfold RatPowGe
    by_cases hp_nn : 0 ≤ p
    · simp only [hp_nn, ↓reduceIte]
      let pn : Nat := p.toNat
      have hpn_eq : (pn : Int) = p := Int.toNat_of_nonneg hp_nn
      rcases Nat.lt_trichotomy pn q with hlt | heq | hgt
      · -- 0 ≤ p < q: use 1 ≤ C ≤ J and J ≤ I
        have h1C : 1 ≤ C := hlt1 (by omega)
        have h1J : 1 ≤ J := R.le_trans h1C hCJ
        have hJ_le_Jq : J ^ pn ≤ J ^ q := by
          have hsplit : J ^ q = J ^ pn * J ^ (q - pn) := by
            rw [← R.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
          rw [hsplit]
          have h1pow : (1 : R) ≤ J ^ (q - pn) := by
            rw [← R.one_pow (q - pn)]
            exact R.pow_le_pow_left (R.le_of_lt R.zero_lt_one) h1J (q - pn)
          calc J ^ pn = J ^ pn * 1 := (R.mul_one _).symm
            _ ≤ J ^ pn * J ^ (q - pn) := R.mul_le_mul_of_nonneg_left h1pow (R.pow_nonneg (R.le_of_lt hJ_pos) pn)
        exact R.le_trans hJ_le_Jq (R.pow_le_pow_left (R.le_of_lt hJ_pos) hJI q)
      · -- p = q: directly from J ≤ I
        change J ^ pn ≤ I ^ q
        rw [heq]; exact R.pow_le_pow_left (R.le_of_lt hJ_pos) hJI q
      · -- q < p ≤ (α+β)q/β: interpolate between J ≤ I and J^(α+β) ≤ I^β (since C ≤ 1)
        have hC1 : C ≤ 1 := hgt1 (by omega)
        have hCα : C ^ α ≤ 1 := by
          rw [← R.one_pow α]; exact R.pow_le_pow_left (R.le_of_lt hC_pos) hC1 α
        have hJαβ : J ^ (α + β) ≤ I ^ β :=
          R.le_trans hholder (by
            calc C ^ α * I ^ β ≤ 1 * I ^ β := R.mul_le_mul_of_nonneg_right hCα (R.pow_nonneg (R.le_of_lt hI_pos) β)
              _ = I ^ β := R.one_mul _)
        -- Exact integer interpolation:
        -- u = (α + β) * q - pn * β ≥ 0, w = pn - q ≥ 0
        -- J^(α * pn) = J^u * (J^(α+β))^w ≤ I^u * (I^β)^w = I^(α * q)
        let u : Nat := (α + β) * q - pn * β
        let w : Nat := pn - q
        have hu_def : pn * β ≤ (α + β) * q := by
          have h1 : (pn : Int) * (β : Int) ≤ ((α + β : Nat) : Int) * (q : Int) := by rwa [hpn_eq]
          have h2 : ((pn * β : Nat) : Int) ≤ (((α + β) * q : Nat) : Int) := by
            simpa only [Int.natCast_mul] using h1
          exact Int.ofNat_le.mp h2
        have h1 : J ^ u ≤ I ^ u := R.pow_le_pow_left (R.le_of_lt hJ_pos) hJI u
        have h2 : (J ^ (α + β)) ^ w ≤ (I ^ β) ^ w :=
          R.pow_le_pow_left (R.pow_nonneg (R.le_of_lt hJ_pos) (α + β)) hJαβ w
        have hprod : J ^ u * (J ^ (α + β)) ^ w ≤ I ^ u * (I ^ β) ^ w :=
          R.le_trans (R.mul_le_mul_of_nonneg_right h1 (R.pow_nonneg (R.pow_nonneg (R.le_of_lt hJ_pos) (α + β)) w))
            (R.mul_le_mul_of_nonneg_left h2 (R.pow_nonneg (R.le_of_lt hI_pos) u))
        rw [← R.pow_mul, ← R.pow_mul, ← R.pow_add, ← R.pow_add] at hprod
        have hexpJ : u + (α + β) * w = pn * α := by
          have hw : q + w = pn := Nat.add_sub_of_le (Nat.le_of_lt hgt)
          have hu : pn * β + u = (α + β) * q := Nat.add_sub_of_le hu_def
          have hlin : (α + β) * q + (α + β) * w = (α + β) * pn := by
            rw [← Nat.mul_add, hw]
          have hlin2 : (α + β) * pn = pn * α + pn * β := by
            rw [Nat.add_mul, Nat.mul_comm α pn, Nat.mul_comm β pn]
          omega
        have hexpI : u + β * w = q * α := by
          have hw : q + w = pn := Nat.add_sub_of_le (Nat.le_of_lt hgt)
          have hu : pn * β + u = (α + β) * q := Nat.add_sub_of_le hu_def
          have hlin : β * q + β * w = β * pn := by rw [← Nat.mul_add, hw]
          have hlin2 : (α + β) * q = q * α + β * q := by
            rw [Nat.add_mul, Nat.mul_comm α q]
          have hcomm : pn * β = β * pn := Nat.mul_comm pn β
          omega
        rw [hexpJ, hexpI, R.pow_mul, R.pow_mul] at hprod
        exact R.le_of_pow_le_pow (R.pow_nonneg (R.le_of_lt hJ_pos) pn)
          (R.pow_nonneg (R.le_of_lt hI_pos) q) hα hprod
    · -- p < 0: use 1 ≤ C ≤ I and 1 ≤ C ≤ J
      simp only [hp_nn, ↓reduceIte]
      have h1C : 1 ≤ C := hlt1 (by omega)
      have h1I : 1 ≤ I ^ q := by
        rw [← R.one_pow q]; exact R.pow_le_pow_left (R.le_of_lt R.zero_lt_one) (R.le_trans h1C hCI) q
      have h1J : 1 ≤ J ^ (-p).toNat := by
        rw [← R.one_pow (-p).toNat]; exact R.pow_le_pow_left (R.le_of_lt R.zero_lt_one) (R.le_trans h1C hCJ) _
      calc (1 : R) = 1 * 1 := (R.mul_one 1).symm
        _ ≤ I ^ q * 1 := R.mul_le_mul_of_nonneg_right h1I (R.le_of_lt R.zero_lt_one)
        _ ≤ I ^ q * J ^ (-p).toNat := R.mul_le_mul_of_nonneg_left h1J (R.pow_nonneg (R.le_of_lt hI_pos) q)

/-- **MAIN THEOREM B (Exact Refutation of Kashuri & Liko Theorem 2.1 Case 1, even at valid λ = 1 + α/β):**
    Take a = 0, b = 7/5, α = 2, β = 2, λ = 2 (= 1 + α/β), and f(x) = x.
    (1) β > 1 and α > 0 (Case 1 of Theorem 2.1).
    (2) Kashuri & Liko's Case 1 condition holds: (b - a)^(α + 2) / (α + 2) = 2401/2500 ≤ 1.
    (3) f(x) = x is admissible with I = J = 16807/15625.
    (4) Yet I < J^2, directly refuting Theorem 2.1 Case 1 even inside the sharp exponent range! -/
theorem refute_kashuri_liko_theorem_2_1_case_1 :
    let a : R := 0
    let b : R := R.ofQ (Q.mk 7 5 (by omega))
    let α : Nat := 2
    let β : Nat := 2
    let I : R := (b - a) ^ (α + β + 1) / R.ofNat (α + β + 1)
    let J : R := I
    1 < β ∧ 0 < α ∧
    (b - a) ^ (α + 2) / R.ofNat (α + 2) ≤ 1 ∧
    Admissible1 a b α β (fun x => x) I J ∧
    I < J ^ 2 := by
  intro a b α β I J
  have hba_eq : b - a = b := by
    change b - 0 = b; rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero]
  have hb_pos : (0 : R) < b := by
    apply R.ofQ_lt
    constructor
    · change RawQ.le (RawQ.ofNat 0) ⟨7, 5, by omega⟩; unfold RawQ.le RawQ.ofNat; dsimp; omega
    · intro h; have hq := Quotient.exact h
      change RawQ.equiv (RawQ.ofNat 0) ⟨7, 5, by omega⟩ at hq; unfold RawQ.equiv RawQ.ofNat at hq; dsimp at hq; omega
  have hab_le : a ≤ b := R.le_of_lt hb_pos
  -- Compute b = 7/5 in R: 5 * b = 7
  have h5b : R.ofNat 5 * b = R.ofNat 7 := by
    change R.ofQ (Q.ofNat 5) * R.ofQ (Q.mk 7 5 (by omega)) = R.ofQ (Q.ofNat 7)
    rw [← R.ofQ_mul]; congr 1
    apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv RawQ.mul RawQ.ofNat; dsimp
  have h5ne : (R.ofNat 5 : R) ≠ 0 := R.ofNat_ne_zero (Nat.succ_pos 4)
  have h4pos : (0 : R) < R.ofNat 4 := R.ofNat_pos (Nat.succ_pos 3)
  have h5pos : (0 : R) < R.ofNat 5 := R.ofNat_pos (Nat.succ_pos 4)
  -- (b - a)^4 / 4 = (7/5)^4 / 4 = 2401 / 2500 ≤ 1
  have hkl : (b - a) ^ (α + 2) / R.ofNat (α + 2) ≤ 1 := by
    rw [hba_eq]
    have h4eq : α + 2 = 4 := rfl
    rw [h4eq]
    have hpow4 : R.ofNat 5 ^ 4 * b ^ 4 = R.ofNat 7 ^ 4 := by
      rw [← R.mul_pow, h5b]
    have h7_4 : R.ofNat 7 ^ 4 = R.ofNat 2401 := by
      simp only [R.pow_succ, R.pow_zero, R.one_mul, ← R.ofNat_mul]
    have h5_4 : R.ofNat 5 ^ 4 = R.ofNat 625 := by
      simp only [R.pow_succ, R.pow_zero, R.one_mul, ← R.ofNat_mul]
    have h2500 : R.ofNat 625 * R.ofNat 4 = R.ofNat 2500 := (R.ofNat_mul 625 4).symm
    have hle_num : R.ofNat 2401 ≤ R.ofNat 2500 := R.ofNat_le_ofNat (by omega)
    rw [← h7_4, ← hpow4, h5_4, ← h2500] at hle_num
    have hpos_den : (0 : R) < R.ofNat 625 * R.ofNat 4 := R.mul_pos (R.ofNat_pos (by omega)) h4pos
    have h1 := R.mul_le_mul_of_nonneg_right hle_num (R.le_of_lt (R.inv_pos hpos_den))
    rw [R.mul_inv_cancel (R.ne_of_gt hpos_den)] at h1
    have hl : R.ofNat 625 * b ^ 4 * R.inv (R.ofNat 625 * R.ofNat 4) = b ^ 4 / R.ofNat 4 := by
      have h625_ne : (R.ofNat 625 : R) ≠ 0 := R.ofNat_ne_zero (by omega)
      have h4_ne : (R.ofNat 4 : R) ≠ 0 := R.ne_of_gt h4pos
      have hinv : R.inv (R.ofNat 625 * R.ofNat 4) = R.inv (R.ofNat 625) * R.inv (R.ofNat 4) := by
        have hmul : (R.ofNat 625 * R.ofNat 4) * (R.inv (R.ofNat 625) * R.inv (R.ofNat 4)) = 1 := by
          rw [R.mul_assoc, ← R.mul_assoc (R.ofNat 4), R.mul_comm (R.ofNat 4) (R.inv (R.ofNat 625)),
              R.mul_assoc (R.inv (R.ofNat 625)), R.mul_inv_cancel h4_ne, R.mul_one, R.mul_inv_cancel h625_ne]
        calc R.inv (R.ofNat 625 * R.ofNat 4) = R.inv (R.ofNat 625 * R.ofNat 4) * 1 := (R.mul_one _).symm
          _ = R.inv (R.ofNat 625 * R.ofNat 4) * ((R.ofNat 625 * R.ofNat 4) * (R.inv (R.ofNat 625) * R.inv (R.ofNat 4))) := by rw [hmul]
          _ = (R.inv (R.ofNat 625 * R.ofNat 4) * (R.ofNat 625 * R.ofNat 4)) * (R.inv (R.ofNat 625) * R.inv (R.ofNat 4)) := (R.mul_assoc _ _ _).symm
          _ = 1 * (R.inv (R.ofNat 625) * R.inv (R.ofNat 4)) := by rw [R.mul_comm (R.inv _), R.mul_inv_cancel (R.ne_of_gt hpos_den)]
          _ = R.inv (R.ofNat 625) * R.inv (R.ofNat 4) := R.one_mul _
      calc R.ofNat 625 * b ^ 4 * R.inv (R.ofNat 625 * R.ofNat 4)
          = (R.ofNat 625 * b ^ 4) * (R.inv (R.ofNat 625) * R.inv (R.ofNat 4)) := by rw [hinv]
        _ = (R.ofNat 625 * R.inv (R.ofNat 625)) * (b ^ 4 * R.inv (R.ofNat 4)) := by
            rw [R.mul_assoc (R.ofNat 625), ← R.mul_assoc (b ^ 4), R.mul_comm (b ^ 4) (R.inv (R.ofNat 625)),
                R.mul_assoc (R.inv (R.ofNat 625)), ← R.mul_assoc (R.ofNat 625)]
        _ = b ^ 4 / R.ofNat 4 := by rw [R.mul_inv_cancel h625_ne, R.one_mul]; rfl
    rwa [hl] at h1
  -- Show 1 < I (since 16807 > 15625), hence I < I^2 = J^2
  have h1_lt_I : 1 < I := by
    change 1 < (b - a) ^ 5 / R.ofNat 5
    rw [hba_eq]
    have hpow5 : R.ofNat 5 ^ 5 * b ^ 5 = R.ofNat 7 ^ 5 := by rw [← R.mul_pow, h5b]
    have h7_5 : R.ofNat 7 ^ 5 = R.ofNat 16807 := by
      simp only [R.pow_succ, R.pow_zero, R.one_mul, ← R.ofNat_mul]
    have h5_5 : R.ofNat 5 ^ 5 = R.ofNat 3125 := by
      simp only [R.pow_succ, R.pow_zero, R.one_mul, ← R.ofNat_mul]
    have h15625 : R.ofNat 3125 * R.ofNat 5 = R.ofNat 15625 := (R.ofNat_mul 3125 5).symm
    have hlt_num : R.ofNat 15625 < R.ofNat 16807 := by
      have hdiff : (16807 : Nat) = 15625 + 1182 := rfl
      rw [hdiff, R.ofNat_add]
      have := R.add_lt_add_left (R.ofNat_pos (by omega : 0 < 1182)) (R.ofNat 15625)
      rwa [R.add_zero] at this
    rw [← h7_5, ← hpow5, h5_5, ← h15625] at hlt_num
    have hpos_den : (0 : R) < R.ofNat 3125 * R.ofNat 5 := R.mul_pos (R.ofNat_pos (by omega)) h5pos
    have h1 := R.mul_lt_mul_of_pos_right hlt_num (R.inv_pos hpos_den)
    rw [R.mul_inv_cancel (R.ne_of_gt hpos_den)] at h1
    have hr : R.ofNat 3125 * b ^ 5 * R.inv (R.ofNat 3125 * R.ofNat 5) = b ^ 5 / R.ofNat 5 := by
      have h3125_ne : (R.ofNat 3125 : R) ≠ 0 := R.ofNat_ne_zero (by omega)
      have hinv : R.inv (R.ofNat 3125 * R.ofNat 5) = R.inv (R.ofNat 3125) * R.inv (R.ofNat 5) := by
        have hmul : (R.ofNat 3125 * R.ofNat 5) * (R.inv (R.ofNat 3125) * R.inv (R.ofNat 5)) = 1 := by
          rw [R.mul_assoc, ← R.mul_assoc (R.ofNat 5), R.mul_comm (R.ofNat 5) (R.inv (R.ofNat 3125)),
              R.mul_assoc (R.inv (R.ofNat 3125)), R.mul_inv_cancel h5ne, R.mul_one, R.mul_inv_cancel h3125_ne]
        calc R.inv (R.ofNat 3125 * R.ofNat 5) = R.inv (R.ofNat 3125 * R.ofNat 5) * 1 := (R.mul_one _).symm
          _ = R.inv (R.ofNat 3125 * R.ofNat 5) * ((R.ofNat 3125 * R.ofNat 5) * (R.inv (R.ofNat 3125) * R.inv (R.ofNat 5))) := by rw [hmul]
          _ = (R.inv (R.ofNat 3125 * R.ofNat 5) * (R.ofNat 3125 * R.ofNat 5)) * (R.inv (R.ofNat 3125) * R.inv (R.ofNat 5)) := (R.mul_assoc _ _ _).symm
          _ = 1 * (R.inv (R.ofNat 3125) * R.inv (R.ofNat 5)) := by rw [R.mul_comm (R.inv _), R.mul_inv_cancel (R.ne_of_gt hpos_den)]
          _ = R.inv (R.ofNat 3125) * R.inv (R.ofNat 5) := R.one_mul _
      calc R.ofNat 3125 * b ^ 5 * R.inv (R.ofNat 3125 * R.ofNat 5)
          = (R.ofNat 3125 * b ^ 5) * (R.inv (R.ofNat 3125) * R.inv (R.ofNat 5)) := by rw [hinv]
        _ = (R.ofNat 3125 * R.inv (R.ofNat 3125)) * (b ^ 5 * R.inv (R.ofNat 5)) := by
            rw [R.mul_assoc (R.ofNat 3125), ← R.mul_assoc (b ^ 5), R.mul_comm (b ^ 5) (R.inv (R.ofNat 3125)),
                R.mul_assoc (R.inv (R.ofNat 3125)), ← R.mul_assoc (R.ofNat 3125)]
        _ = b ^ 5 / R.ofNat 5 := by rw [R.mul_inv_cancel h3125_ne, R.one_mul]; rfl
    rwa [hr] at h1
  have hI_lt_J2 : I < J ^ 2 := by
    have hI_pos : 0 < I := R.lt_trans R.zero_lt_one h1_lt_I
    have hmul := R.mul_lt_mul_of_pos_left h1_lt_I hI_pos
    rw [R.mul_one] at hmul
    change I < I ^ 2
    rw [R.pow_succ, R.pow_one]; exact hmul
  have hadm_lin : Admissible1 a b α β (fun x => (1 : R) * (x - a)) ((1 : R) ^ (α + β) * I) ((1 : R) ^ β * I) :=
    linear_admissible1 hab_le (R.le_refl 1)
  rw [R.one_pow, R.one_pow, R.one_mul] at hadm_lin
  have hfun_eq : (fun x : R => (1 : R) * (x - a)) = (fun x => x) := by
    funext x; change (1 : R) * (x - 0) = x; rw [R.one_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
  rw [hfun_eq] at hadm_lin
  exact ⟨by omega, by omega, hkl, hadm_lin, hI_lt_J2⟩

/-- Admissibility predicate for Open Problem 2 (eq. 1.5, p. 878). -/
structure Admissible2 (a b : R) (f g h φ : R → R) (If Ih IA IB : R) : Prop where
  hf_pos : ∀ x, a ≤ x → x ≤ b → 0 < f x
  hg_pos : ∀ x, a ≤ x → x ≤ b → 0 < g x
  hh_pos : ∀ x, a ≤ x → x ≤ b → 0 < h x
  hfh : ∀ x, a ≤ x → x ≤ b → f x ≤ h x
  hfh_dec : ∀ x y, a ≤ x → x ≤ y → y ≤ b → f y / h y ≤ f x / h x
  hf_inc : ∀ x y, a ≤ x → x ≤ y → y ≤ b → f x ≤ f y
  hg_inc : ∀ x y, a ≤ x → x ≤ y → y ≤ b → g x ≤ g y
  hφ0 : φ 0 = 0
  hφ_pos : ∀ t, 0 < t → 0 < φ t
  hφ_conv : ∀ t u v, 0 ≤ t → t ≤ 1 → 0 ≤ u → 0 ≤ v →
    φ (t * u + (1 - t) * v) ≤ t * φ u + (1 - t) * φ v
  hIf : HasRiemannIntegral f a b If
  hIh : HasRiemannIntegral h a b Ih
  hIA : HasRiemannIntegral (fun x => φ (f x) * g x) a b IA
  hIB : HasRiemannIntegral (fun x => φ (h x) * g x) a b IB
  hIhw : ∃ Ihw, HasRiemannIntegral (fun x => h x * ((φ (f x) / f x) * g x)) a b Ihw

/-- Theorem 1.2 (Liu-Ngo-Huy 2009), proved from scratch via Chebyshev's integral inequality:
    (∫ f) * (∫ φ(h) g) ≥ (∫ h) * (∫ φ(f) g). -/
theorem theorem_1_2_from_scratch {a b : R} (hab : a < b) {f g h φ : R → R} {If Ih IA IB : R}
    (hadm : Admissible2 a b f g h φ If Ih IA IB) :
    Ih * IA ≤ If * IB := by
  have hab_le : a ≤ b := R.le_of_lt hab
  -- Convexity with φ(0) = 0 implies φ(u)/u ≤ φ(v)/v for 0 < u ≤ v
  have hφ_slope : ∀ u v : R, 0 < u → u ≤ v → φ u / u ≤ φ v / v := by
    intro u v hu huv
    have hv : 0 < v := R.lt_of_lt_of_le hu huv
    have ht0 : 0 ≤ u / v := R.mul_nonneg (R.le_of_lt hu) (R.le_of_lt (R.inv_pos hv))
    have ht1 : u / v ≤ 1 := by
      have h1 := R.mul_le_mul_of_nonneg_right huv (R.le_of_lt (R.inv_pos hv))
      rwa [R.mul_inv_cancel (R.ne_of_gt hv)] at h1
    have hc := hadm.hφ_conv (u / v) v 0 ht0 ht1 (R.le_of_lt hv) (R.le_refl 0)
    rw [R.div_mul_cancel (R.ne_of_gt hv), R.mul_zero, R.add_zero, hadm.hφ0, R.mul_zero, R.add_zero] at hc
    -- φ u ≤ (u / v) * φ v → φ u / u ≤ φ v / v
    have h1 := R.mul_le_mul_of_nonneg_right hc (R.le_of_lt (R.inv_pos hu))
    have hr : (u / v) * φ v * R.inv u = φ v / v := by
      change (u * R.inv v) * φ v * R.inv u = φ v * R.inv v
      rw [R.mul_assoc u, R.mul_comm u, R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hu), R.mul_one, R.mul_comm]
    rwa [hr] at h1
  let p : R → R := fun x => f x / h x
  let q : R → R := fun x => (φ (f x) / f x) * g x
  have hq_inc : ∀ x y, a ≤ x → x ≤ y → y ≤ b → q x ≤ q y := by
    intro x y hx hxy hy
    have hfx := hadm.hf_pos x hx (R.le_trans hxy hy)
    have hfy := hadm.hf_pos y (R.le_trans hx hxy) hy
    have hgx := hadm.hg_pos x hx (R.le_trans hxy hy)
    have hslope := hφ_slope (f x) (f y) hfx (hadm.hf_inc x y hx hxy hy)
    have hslope_nn : 0 ≤ φ (f y) / f y := R.le_of_lt (R.div_pos (hadm.hφ_pos _ hfy) hfy)
    exact R.le_trans (R.mul_le_mul_of_nonneg_right hslope (R.le_of_lt hgx))
      (R.mul_le_mul_of_nonneg_left (hadm.hg_inc x y hx hxy hy) hslope_nn)
  rcases hadm.hIhw with ⟨Ihw, hIhw⟩
  have hIhp : HasRiemannIntegral (fun x => h x * p x) a b If := by
    -- h x * (f x / h x) = f x on [a, b]
    intro ε hε; rcases hadm.hIf ε hε with ⟨δ, hδ, hP⟩
    refine ⟨δ, hδ, fun P hPm => ?_⟩
    have hsum : P.riemannSum (fun x => h x * p x) = P.riemannSum f := by
      unfold TaggedPartition.riemannSum; apply finSum_congr; intro i hi
      dsimp only
      have ⟨hlo, hhi⟩ := P.tag_bounds hi
      have hhp : h (P.tags i) * p (P.tags i) = f (P.tags i) := by
        dsimp [p]; rw [R.mul_comm (h (P.tags i)), R.div_mul_cancel (R.ne_of_gt (hadm.hh_pos _ hlo hhi))]
      rw [hhp]
    rw [hsum]; exact hP P hPm
  have hIhpq : HasRiemannIntegral (fun x => h x * p x * q x) a b IA := by
    intro ε hε; rcases hadm.hIA ε hε with ⟨δ, hδ, hP⟩
    refine ⟨δ, hδ, fun P hPm => ?_⟩
    have hsum : P.riemannSum (fun x => h x * p x * q x) = P.riemannSum (fun x => φ (f x) * g x) := by
      unfold TaggedPartition.riemannSum; apply finSum_congr; intro i hi
      dsimp only
      have ⟨hlo, hhi⟩ := P.tag_bounds hi
      have hhpq : h (P.tags i) * p (P.tags i) * q (P.tags i) = φ (f (P.tags i)) * g (P.tags i) := by
        dsimp [p, q]
        have h1 : h (P.tags i) * (f (P.tags i) / h (P.tags i)) = f (P.tags i) := by
          rw [R.mul_comm, R.div_mul_cancel (R.ne_of_gt (hadm.hh_pos _ hlo hhi))]
        rw [h1, ← R.mul_assoc, R.mul_comm (f (P.tags i)), R.div_mul_cancel (R.ne_of_gt (hadm.hf_pos _ hlo hhi))]
      rw [hhpq]
    rw [hsum]; exact hP P hPm
  have hcheb := chebyshev_integral hab_le (fun x hx1 hx2 => R.le_of_lt (hadm.hh_pos x hx1 hx2))
    hadm.hfh_dec hq_inc hadm.hIh hIhp hIhw hIhpq
  -- Ihw ≤ IB because h(x) * (φ(f(x))/f(x)) * g(x) ≤ h(x) * (φ(h(x))/h(x)) * g(x) = φ(h(x)) * g(x)
  have hIhw_le_IB : Ihw ≤ IB := by
    apply HasRiemannIntegral.mono hab_le _ hIhw hadm.hIB
    intro x hx1 hx2
    have hfx := hadm.hf_pos x hx1 hx2
    have hhx := hadm.hh_pos x hx1 hx2
    have hgx := hadm.hg_pos x hx1 hx2
    have hslope := hφ_slope (f x) (h x) hfx (hadm.hfh x hx1 hx2)
    have h1 := R.mul_le_mul_of_nonneg_left (R.mul_le_mul_of_nonneg_right hslope (R.le_of_lt hgx)) (R.le_of_lt hhx)
    have hr : h x * ((φ (h x) / h x) * g x) = φ (h x) * g x := by
      rw [← R.mul_assoc, R.mul_comm (h x), R.div_mul_cancel (R.ne_of_gt hhx)]
    rwa [hr] at h1
  have hIf_nn : 0 ≤ If := HasRiemannIntegral.nonneg hab_le (fun x hx1 hx2 => R.le_of_lt (hadm.hf_pos x hx1 hx2)) hadm.hIf
  exact R.le_trans hcheb (R.mul_le_mul_of_nonneg_left hIhw_le_IB hIf_nn)

/-- Exact algebraic form of `If / Ih ≥ IA^(p1/q1) / IB^(p2/q2)` for positive reals `If, Ih, IA, IB > 0`
    and rational exponents `δ = p1/q1`, `λ = p2/q2` (`q1, q2 > 0`).
    Raising to `q1 * q2 > 0` and clearing negative powers gives an exact polynomial inequality. -/
def RatRatioGe (If Ih IA IB : R) (p1 : Int) (q1 : Nat) (p2 : Int) (q2 : Nat) : Prop :=
  let lhs_pos : R := (If ^ (q1 * q2)) * (if 0 ≤ p2 then IB ^ (p2.toNat * q1) else 1) *
    (if 0 ≤ p1 then 1 else IA ^ ((-p1).toNat * q2))
  let rhs_pos : R := (Ih ^ (q1 * q2)) * (if 0 ≤ p1 then IA ^ (p1.toNat * q2) else 1) *
    (if 0 ≤ p2 then 1 else IB ^ ((-p2).toNat * q1))
  rhs_pos ≤ lhs_pos

/-- Constant test family for Open Problem 2: f = c1, h = c2 (0 < c1 ≤ c2), g = κ > 0, φ = id. -/
theorem const_admissible2 {a b c1 c2 κ : R} (_hab : a < b) (hc1 : 0 < c1) (hc12 : c1 ≤ c2) (hκ : 0 < κ) :
    Admissible2 a b (fun _ => c1) (fun _ => κ) (fun _ => c2) (fun t => t)
      (c1 * (b - a)) (c2 * (b - a)) ((c1 * κ) * (b - a)) ((c2 * κ) * (b - a)) := by
  have hc2 : 0 < c2 := R.lt_of_lt_of_le hc1 hc12
  refine {
    hf_pos := fun _ _ _ => hc1
    hg_pos := fun _ _ _ => hκ
    hh_pos := fun _ _ _ => hc2
    hfh := fun _ _ _ => hc12
    hfh_dec := fun _ _ _ _ _ => R.le_refl _
    hf_inc := fun _ _ _ _ _ => R.le_refl _
    hg_inc := fun _ _ _ _ _ => R.le_refl _
    hφ0 := rfl
    hφ_pos := fun _ ht => ht
    hφ_conv := fun _ _ _ _ _ _ _ => R.le_refl _
    hIf := HasRiemannIntegral.const c1 a b
    hIh := HasRiemannIntegral.const c2 a b
    hIA := HasRiemannIntegral.const (c1 * κ) a b
    hIB := HasRiemannIntegral.const (c2 * κ) a b
    hIhw := ⟨(c2 * ((c1 / c1) * κ)) * (b - a), HasRiemannIntegral.const _ a b⟩
  }

/-- **MAIN THEOREM C (Complete Universal Characterization of Open Problem 2):**
    For all a < b and all rational exponents δ = p1 / q1, λ = p2 / q2 (q1, q2 > 0),
    inequality (1.5) holds for ALL admissible (f, g, h, φ) on [a, b]
    IF AND ONLY IF δ = λ ≥ 1 (i.e. p1 * q2 = p2 * q1 ∧ q1 ≤ p1). -/
theorem open_problem_2_complete_characterization
    {a b : R} (hab : a < b) {p1 : Int} {q1 : Nat} (hq1 : 0 < q1) {p2 : Int} {q2 : Nat} (hq2 : 0 < q2) :
    (∀ f g h φ If Ih IA IB, Admissible2 a b f g h φ If Ih IA IB → RatRatioGe If Ih IA IB p1 q1 p2 q2) ↔
    (p1 * (q2 : Int) = p2 * (q1 : Int) ∧ (q1 : Int) ≤ p1) := by
  have hL_pos : 0 < b - a := R.sub_pos.mpr hab
  have hq12_pos : 0 < q1 * q2 := Nat.mul_pos hq1 hq2
  constructor
  · -- Necessity (→)
    intro huniv
    -- Step 1: Test c1 = c2 = 1, g = κ > 0, φ = id. Here If = Ih = L, IA = IB = κ * L.
    -- Choosing κ = 2 / L gives IA = IB = 2; choosing κ = 1 / (2 * L) gives IA = IB = 1/2.
    have heq_exp : p1 * (q2 : Int) = p2 * (q1 : Int) := by
      have htest_val : ∀ v : R, 0 < v → RatRatioGe (b - a) (b - a) v v p1 q1 p2 q2 := by
        intro v hv
        have hκ : 0 < v / (b - a) := R.div_pos hv hL_pos
        have hadm := const_admissible2 hab R.zero_lt_one (R.le_refl 1) hκ
        have hres := huniv _ _ _ _ _ _ _ _ hadm
        have h1L : (1 : R) * (b - a) = b - a := R.one_mul _
        have hvL : (1 : R) * (v / (b - a)) * (b - a) = v := by
          rw [R.one_mul, R.div_mul_cancel (R.ne_of_gt hL_pos)]
        rwa [h1L, hvL] at hres
      -- Cancel (b - a)^(q1*q2) > 0 from RatRatioGe (b - a) (b - a) v v
      have hcancel : ∀ v : R, 0 < v →
          (if 0 ≤ p1 then v ^ (p1.toNat * q2) else 1) * (if 0 ≤ p2 then 1 else v ^ ((-p2).toNat * q1)) ≤
          (if 0 ≤ p2 then v ^ (p2.toNat * q1) else 1) * (if 0 ≤ p1 then 1 else v ^ ((-p1).toNat * q2)) := by
        intro v hv
        have hr := htest_val v hv
        unfold RatRatioGe at hr; dsimp only at hr
        rw [R.mul_assoc ((b - a) ^ (q1 * q2)), R.mul_assoc ((b - a) ^ (q1 * q2))] at hr
        have hinv_cancel : R.inv ((b - a) ^ (q1 * q2)) * (b - a) ^ (q1 * q2) = 1 := by
          rw [R.mul_comm, R.mul_inv_cancel (R.ne_of_gt (R.pow_pos hL_pos (q1 * q2)))]
        have h1 := R.mul_le_mul_of_nonneg_left hr (R.le_of_lt (R.inv_pos (R.pow_pos hL_pos (q1 * q2))))
        rw [← R.mul_assoc (R.inv ((b - a) ^ (q1 * q2))), hinv_cancel, R.one_mul] at h1
        rwa [← R.mul_assoc (R.inv ((b - a) ^ (q1 * q2))), hinv_cancel, R.one_mul] at h1
      -- Helper: for any n m : Nat, if 2^n ≤ 2^m then n ≤ m
      have h2_pow_le : ∀ n m : Nat, (2 : R) ^ n ≤ (2 : R) ^ m → n ≤ m := by
        intro n m hle
        apply Classical.byContradiction; intro hnot
        have hlt : m < n := by omega
        have h2gt1 : (1 : R) < 2 := by
          have := R.add_lt_add_left R.zero_lt_one (1 : R); rw [R.add_zero] at this
          have h11 : (1 : R) + 1 = 2 := by change R.ofNat 1 + R.ofNat 1 = R.ofNat 2; exact (R.ofNat_add 1 1).symm
          rwa [h11] at this
        have h1_lt : (1 : R) < (2 : R) ^ (n - m) := by
          rw [← R.one_pow (n - m)]
          exact R.pow_lt_pow_left (R.le_of_lt R.zero_lt_one) h2gt1 (by omega)
        have hsplit : (2 : R) ^ n = (2 : R) ^ m * (2 : R) ^ (n - m) := by
          rw [← R.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
        have hgt : (2 : R) ^ m < (2 : R) ^ n := by
          rw [hsplit]
          have := R.mul_lt_mul_of_pos_left h1_lt (R.pow_pos (R.ofNat_pos (Nat.succ_pos 1)) m)
          rwa [R.mul_one] at this
        exact hle hgt
      -- Apply hcancel to v = 2 and v = 1/2
      have h2pos : (0 : R) < 2 := R.ofNat_pos (Nat.succ_pos 1)
      have h2ne : (2 : R) ≠ 0 := R.ne_of_gt h2pos
      have h2 := hcancel 2 h2pos
      have hhalf := hcancel (1 / 2) (R.div_pos R.zero_lt_one h2pos)
      have hinv_pow : ∀ k : Nat, (1 / 2 : R) ^ k * (2 : R) ^ k = 1 := fun k => by
        rw [← R.mul_pow, R.div_mul_cancel h2ne, R.one_pow]
      by_cases hp1 : 0 ≤ p1 <;> by_cases hp2 : 0 ≤ p2
      · simp only [hp1, hp2, ↓reduceIte, R.mul_one] at h2 hhalf
        have hle1 : p1.toNat * q2 ≤ p2.toNat * q1 := h2_pow_le _ _ h2
        have hle2 : p2.toNat * q1 ≤ p1.toNat * q2 := by
          apply h2_pow_le
          have hm := R.mul_le_mul_of_nonneg_right hhalf (R.pow_nonneg (R.le_of_lt h2pos) (p1.toNat * q2 + p2.toNat * q1))
          rw [R.pow_add, ← R.mul_assoc ((1 / 2 : R) ^ (p1.toNat * q2)), hinv_pow, R.one_mul,
              R.mul_comm ((2 : R) ^ (p1.toNat * q2)), ← R.mul_assoc ((1 / 2 : R) ^ (p2.toNat * q1)),
              hinv_pow, R.one_mul] at hm
          exact hm
        have heq_nat : p1.toNat * q2 = p2.toNat * q1 := Nat.le_antisymm hle1 hle2
        have hp1_eq : (p1.toNat : Int) = p1 := Int.toNat_of_nonneg hp1
        have hp2_eq : (p2.toNat : Int) = p2 := Int.toNat_of_nonneg hp2
        have hcast : ((p1.toNat * q2 : Nat) : Int) = ((p2.toNat * q1 : Nat) : Int) := congrArg Nat.cast heq_nat
        simpa only [Int.natCast_mul, hp1_eq, hp2_eq] using hcast
      · simp only [hp1, hp2, ↓reduceIte, R.mul_one] at h2
        rw [← R.pow_add] at h2
        have hle0 : p1.toNat * q2 + (-p2).toNat * q1 ≤ 0 := h2_pow_le _ 0 h2
        have hpos : 0 < (-p2).toNat * q1 := Nat.mul_pos (by omega) hq1
        omega
      · simp only [hp1, hp2, ↓reduceIte, R.one_mul] at hhalf
        rw [← R.pow_add] at hhalf
        have h2p := R.pow_pos h2pos (p2.toNat * q1 + (-p1).toNat * q2)
        have hm := R.mul_le_mul_of_nonneg_right hhalf (R.le_of_lt h2p)
        rw [R.one_mul, hinv_pow] at hm
        have hle0 : p2.toNat * q1 + (-p1).toNat * q2 ≤ 0 := h2_pow_le _ 0 hm
        have hpos : 0 < (-p1).toNat * q2 := Nat.mul_pos (by omega) hq2
        omega
      · simp only [hp1, hp2, ↓reduceIte, R.one_mul] at h2 hhalf
        have hle1 : (-p2).toNat * q1 ≤ (-p1).toNat * q2 := h2_pow_le _ _ h2
        have hle2 : (-p1).toNat * q2 ≤ (-p2).toNat * q1 := by
          apply h2_pow_le
          have hm := R.mul_le_mul_of_nonneg_right hhalf (R.pow_nonneg (R.le_of_lt h2pos) ((-p2).toNat * q1 + (-p1).toNat * q2))
          rw [R.pow_add, ← R.mul_assoc ((1 / 2 : R) ^ ((-p2).toNat * q1)), hinv_pow, R.one_mul,
              R.mul_comm ((2 : R) ^ ((-p2).toNat * q1)), ← R.mul_assoc ((1 / 2 : R) ^ ((-p1).toNat * q2)),
              hinv_pow, R.one_mul] at hm
          exact hm
        have heq_nat : (-p2).toNat * q1 = (-p1).toNat * q2 := Nat.le_antisymm hle1 hle2
        have hp1_eq : ((-p1).toNat : Int) = -p1 := Int.toNat_of_nonneg (by omega)
        have hp2_eq : ((-p2).toNat : Int) = -p2 := Int.toNat_of_nonneg (by omega)
        have hcast : (((-p2).toNat * q1 : Nat) : Int) = (((-p1).toNat * q2 : Nat) : Int) := congrArg Nat.cast heq_nat
        simp only [Int.natCast_mul, hp1_eq, hp2_eq, Int.neg_mul] at hcast
        omega
    -- Step 2: Test c1 = 1, c2 = 2, g = 1 / L, φ = id. Here If = L, Ih = 2*L, IA = 1, IB = 2.
    refine ⟨heq_exp, ?_⟩
    have hκ : 0 < 1 / (b - a) := R.div_pos R.zero_lt_one hL_pos
    have h12 : (1 : R) ≤ 2 := R.ofNat_le_ofNat (Nat.le_succ 1)
    have hadm := const_admissible2 hab R.zero_lt_one h12 hκ
    have hres := huniv _ _ _ _ _ _ _ _ hadm
    have h1L : (1 : R) * (b - a) = b - a := R.one_mul _
    have hIA : (1 : R) * (1 / (b - a)) * (b - a) = 1 := by
      rw [R.one_mul, R.div_mul_cancel (R.ne_of_gt hL_pos)]
    have hIB : (2 : R) * (1 / (b - a)) * (b - a) = 2 := by
      rw [R.mul_assoc, R.div_mul_cancel (R.ne_of_gt hL_pos), R.mul_one]
    rw [h1L, hIA, hIB] at hres
    unfold RatRatioGe at hres; dsimp only at hres
    rw [R.mul_pow 2 (b - a) (q1 * q2)] at hres
    -- Cancel (b - a)^(q1*q2) > 0
    have hcancel_L : ∀ x y : R, (b - a) ^ (q1 * q2) * x ≤ (b - a) ^ (q1 * q2) * y → x ≤ y := fun x y hxy => by
      have h1 := R.mul_le_mul_of_nonneg_left hxy (R.le_of_lt (R.inv_pos (R.pow_pos hL_pos (q1 * q2))))
      rwa [← R.mul_assoc, ← R.mul_assoc, R.mul_comm (R.inv _),
           R.mul_inv_cancel (R.ne_of_gt (R.pow_pos hL_pos (q1 * q2))), R.one_mul, R.one_mul] at h1
    have h2_pow_le : ∀ n m : Nat, (2 : R) ^ n ≤ (2 : R) ^ m → n ≤ m := by
      intro n m hle
      apply Classical.byContradiction; intro hnot
      have hlt : m < n := by omega
      have h2gt1 : (1 : R) < 2 := by
        have := R.add_lt_add_left R.zero_lt_one (1 : R); rw [R.add_zero] at this
        have h11 : (1 : R) + 1 = 2 := by change R.ofNat 1 + R.ofNat 1 = R.ofNat 2; exact (R.ofNat_add 1 1).symm
        rwa [h11] at this
      have h1_lt : (1 : R) < (2 : R) ^ (n - m) := by
        rw [← R.one_pow (n - m)]; exact R.pow_lt_pow_left (R.le_of_lt R.zero_lt_one) h2gt1 (by omega)
      have hsplit : (2 : R) ^ n = (2 : R) ^ m * (2 : R) ^ (n - m) := by
        rw [← R.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
      have hgt : (2 : R) ^ m < (2 : R) ^ n := by
        rw [hsplit]
        have := R.mul_lt_mul_of_pos_left h1_lt (R.pow_pos (R.ofNat_pos (Nat.succ_pos 1)) m)
        rwa [R.mul_one] at this
      exact hle hgt
    by_cases hp1 : 0 ≤ p1
    · have hp2 : 0 ≤ p2 := by
        have h1 : 0 ≤ p1 * (q2 : Int) := Int.mul_nonneg hp1 (Int.natCast_nonneg q2)
        rw [heq_exp] at h1
        exact Classical.byContradiction fun hn => by
          have : p2 * (q1 : Int) < 0 := Int.mul_neg_of_neg_of_pos (by omega) (Int.natCast_pos.mpr hq1)
          omega
      simp only [hp1, hp2, ↓reduceIte, R.one_pow, R.mul_one] at hres
      rw [R.mul_comm ((2 : R) ^ (q1 * q2)) ((b - a) ^ (q1 * q2))] at hres
      have hle := hcancel_L _ _ hres
      have hle_nat := h2_pow_le _ _ hle
      have h1 : (q1 : Int) * (q2 : Int) ≤ p2 * (q1 : Int) := by
        have : q1 * q2 ≤ p2.toNat * q1 := hle_nat
        have hp2_eq : (p2.toNat : Int) = p2 := Int.toNat_of_nonneg hp2
        have h2 : ((q1 * q2 : Nat) : Int) ≤ ((p2.toNat * q1 : Nat) : Int) := Int.ofNat_le.mpr this
        simp only [Int.natCast_mul, hp2_eq] at h2; exact h2
      rw [← heq_exp] at h1
      exact Int.le_of_mul_le_mul_right h1 (Int.natCast_pos.mpr hq2)
    · have hp2 : ¬(0 ≤ p2) := by
        intro hp2_nn
        have h1 : 0 ≤ p2 * (q1 : Int) := Int.mul_nonneg hp2_nn (Int.natCast_nonneg q1)
        rw [← heq_exp] at h1
        have h2 : p1 * (q2 : Int) < 0 := Int.mul_neg_of_neg_of_pos (by omega) (Int.natCast_pos.mpr hq2)
        omega
      simp only [hp1, hp2, ↓reduceIte, R.one_pow, R.mul_one] at hres
      rw [R.mul_comm ((2 : R) ^ (q1 * q2)) ((b - a) ^ (q1 * q2)), R.mul_assoc ((b - a) ^ (q1 * q2))] at hres
      have hres' : (b - a) ^ (q1 * q2) * ((2 : R) ^ (q1 * q2) * (2 : R) ^ ((-p2).toNat * q1)) ≤ (b - a) ^ (q1 * q2) * 1 := by
        rwa [R.mul_one]
      have hle := hcancel_L _ _ hres'
      rw [← R.pow_add] at hle
      have hle0 := h2_pow_le _ 0 hle
      omega
  · -- Sufficiency (←): δ = λ ≥ 1, so by Theorem 1.2, (IA / IB) ≤ (If / Ih) ≤ 1
    intro ⟨heq_exp, hq1_le_p1⟩ f g h φ If Ih IA IB hadm
    have hcheb := theorem_1_2_from_scratch hab hadm
    have hp1 : 0 ≤ p1 := by omega
    have hp2 : 0 ≤ p2 := by
      have h1 : 0 ≤ p1 * (q2 : Int) := Int.mul_nonneg hp1 (Int.natCast_nonneg q2)
      rw [heq_exp] at h1
      exact Classical.byContradiction fun hn => by
        have : p2 * (q1 : Int) < 0 := Int.mul_neg_of_neg_of_pos (by omega) (Int.natCast_pos.mpr hq1)
        omega
    unfold RatRatioGe; simp only [hp1, hp2, ↓reduceIte, R.mul_one]
    have hexp_eq : p1.toNat * q2 = p2.toNat * q1 := by
      have hp1_eq : (p1.toNat : Int) = p1 := Int.toNat_of_nonneg hp1
      have hp2_eq : (p2.toNat : Int) = p2 := Int.toNat_of_nonneg hp2
      have hcast : ((p1.toNat * q2 : Nat) : Int) = ((p2.toNat * q1 : Nat) : Int) := by
        simp only [Int.natCast_mul, hp1_eq, hp2_eq]; exact heq_exp
      exact Int.ofNat.inj hcast
    let m : Nat := p1.toNat * q2
    have hm_ge : q1 * q2 ≤ m := by
      have h1 : q1 ≤ p1.toNat := by omega
      exact Nat.mul_le_mul_right q2 h1
    have hIf_nn : 0 ≤ If := HasRiemannIntegral.nonneg (R.le_of_lt hab) (fun x hx1 hx2 => R.le_of_lt (hadm.hf_pos x hx1 hx2)) hadm.hIf
    have hIh_nn : 0 ≤ Ih := HasRiemannIntegral.nonneg (R.le_of_lt hab) (fun x hx1 hx2 => R.le_of_lt (hadm.hh_pos x hx1 hx2)) hadm.hIh
    have hIA_nn : 0 ≤ IA := HasRiemannIntegral.nonneg (R.le_of_lt hab) (fun x hx1 hx2 =>
      R.le_of_lt (R.mul_pos (hadm.hφ_pos _ (hadm.hf_pos x hx1 hx2)) (hadm.hg_pos x hx1 hx2))) hadm.hIA
    have hIB_nn : 0 ≤ IB := HasRiemannIntegral.nonneg (R.le_of_lt hab) (fun x hx1 hx2 =>
      R.le_of_lt (R.mul_pos (hadm.hφ_pos _ (hadm.hh_pos x hx1 hx2)) (hadm.hg_pos x hx1 hx2))) hadm.hIB
    have hIA_le_IB : IA ≤ IB := by
      apply HasRiemannIntegral.mono (R.le_of_lt hab) _ hadm.hIA hadm.hIB
      intro x hx1 hx2
      have hfx := hadm.hf_pos x hx1 hx2
      have hhx := hadm.hh_pos x hx1 hx2
      have hfh := hadm.hfh x hx1 hx2
      -- φ is increasing on [0, ∞): φ(f x) ≤ (f x / h x) * φ(h x) ≤ φ(h x)
      have ht0 : 0 ≤ f x / h x := R.mul_nonneg (R.le_of_lt hfx) (R.le_of_lt (R.inv_pos hhx))
      have ht1 : f x / h x ≤ 1 := by
        have h1 := R.mul_le_mul_of_nonneg_right hfh (R.le_of_lt (R.inv_pos hhx))
        rwa [R.mul_inv_cancel (R.ne_of_gt hhx)] at h1
      have hc := hadm.hφ_conv (f x / h x) (h x) 0 ht0 ht1 (R.le_of_lt hhx) (R.le_refl 0)
      rw [R.div_mul_cancel (R.ne_of_gt hhx), R.mul_zero, R.add_zero, hadm.hφ0, R.mul_zero, R.add_zero] at hc
      have hφ_le : φ (f x) ≤ φ (h x) := R.le_trans hc (by
        have := R.mul_le_mul_of_nonneg_right ht1 (R.le_of_lt (hadm.hφ_pos _ hhx))
        rwa [R.one_mul] at this)
      exact R.mul_le_mul_of_nonneg_right hφ_le (R.le_of_lt (hadm.hg_pos x hx1 hx2))
    rw [← hexp_eq]
    -- Need: Ih^(q1*q2) * IA^m ≤ If^(q1*q2) * IB^m
    -- Split m = q1*q2 + (m - q1*q2):
    -- (Ih * IA)^(q1*q2) * IA^(m - q1*q2) ≤ (If * IB)^(q1*q2) * IB^(m - q1*q2)
    have hsplit : m = q1 * q2 + (m - q1 * q2) := (Nat.add_sub_of_le hm_ge).symm
    change Ih ^ (q1 * q2) * IA ^ m ≤ If ^ (q1 * q2) * IB ^ m
    rw [hsplit, R.pow_add IA, R.pow_add IB, ← R.mul_assoc, ← R.mul_assoc, ← R.mul_pow, ← R.mul_pow]
    have h1 := R.pow_le_pow_left (R.mul_nonneg hIh_nn hIA_nn) hcheb (q1 * q2)
    have h2 := R.pow_le_pow_left hIA_nn hIA_le_IB (m - q1 * q2)
    exact R.le_trans (R.mul_le_mul_of_nonneg_right h1 (R.pow_nonneg hIA_nn _))
      (R.mul_le_mul_of_nonneg_left h2 (R.pow_nonneg (R.mul_nonneg hIf_nn hIB_nn) _))

end Form20742

#print axioms Form20742.open_problem_1_complete_characterization
#print axioms Form20742.refute_kashuri_liko_theorem_2_1_case_1
#print axioms Form20742.open_problem_2_complete_characterization

