import Std
namespace Community
-- n = total order minus one. s = own size minus the other size.
def Good (n d s h : Int) := d*(s-1) ≤ n*h

theorem ratio (a b i j : Int) :
    j*(a-1) ≤ i*b ↔ Good (a+b-1) (i+j) (a-b) (i-j) := by
  unfold Good
  have e : (a+b-1)*(i-j) - (i+j)*(a-b-1) = 2*(i*b-j*(a-1)) := by grind
  omega

theorem twins (a b i j : Int) (hn : i+j < a+b)
    (ha : j*(a-1) ≤ (i-1)*b) (hb : i*(b-1) ≤ (j-1)*a) : False := by
  have e : (i-1)*b - j*(a-1) + ((j-1)*a-i*(b-1)) = i-a+(j-b) := by grind
  omega

def test (b : Bool) (x d s : Int) : Prop :=
  if b then d*s ≤ 20*x else 20*x ≤ d*s
instance (b : Bool) (x d s : Int) : Decidable (test b x d s) := by
  unfold test; split <;> infer_instance
def bit (b : Bool) : Int := if b then 1 else 0
def macroOK (i j k l r : Bool) :=
  let a := 4*bit i + 6*bit j
  let b := 4*bit k + 3*bit l + 3*bit r
  let s := a+b
  test i a 10 s ∧ test j a 10 s ∧ test k b 10 s ∧
  test l (b-3*bit r) 7 s ∧ test r (b-3*bit l) 7 s
instance (i j k l r : Bool) : Decidable (macroOK i j k l r) := by
  unfold macroOK; dsimp only; infer_instance

theorem cores : ∀ i j k l r : Bool, macroOK i j k l r →
    i = j ∧ k = l ∧ k = r := by decide

-- y's complementary inequality; e = +1 when exceptional vertex lies in B.
theorem orient (n d D e : Int) (p : n < 3*d) (q : d < n)
    (hd : 0 < d) (bitE : e = 1 ∨ e = -1)
    (hy : n*e ≤ d*(D-1)) : 0 ≤ D+1 ∧ (D ≤ 2 → e = -1) := by
  constructor
  · apply Classical.byContradiction; intro h
    have := Int.mul_le_mul_of_nonneg_left (show D-1 ≤ -3 by omega) (Int.le_of_lt hd)
    rcases bitE with rfl|rfl <;> omega
  · intro h
    have := Int.mul_le_mul_of_nonneg_left (show D-1 ≤ 1 by omega) (Int.le_of_lt hd)
    rcases bitE with rfl|rfl <;> omega

-- density strictly above 11/20; a positive surplus costs at least that much.
theorem cost (n d D h : Int) (hn : 0 < n) (p : 11*n < 20*d)
    (hd : 1 ≤ D) (ok : Good n d D h) : 11*(D-1) ≤ 20*h := by
  unfold Good at ok
  have u := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt p) (show 0 ≤ D-1 by omega)
  have v : n*(11*(D-1)) ≤ n*(20*h) := by
    calc
      _ = 11*n*(D-1) := by grind
      _ ≤ 20*d*(D-1) := u
      _ = 20*(d*(D-1)) := by grind
      _ ≤ 20*(n*h) := by omega
      _ = _ := by grind
  exact Int.le_of_mul_le_mul_left v hn

-- gap = signed surplus of vertices in the non-port parts of modules.
theorem bulk (D gap err m g L : Int) (_hp : 0 ≤ m) (_hg : 0 ≤ g)
    (size : 100*(m+g+1) ≤ L) (eq : D = 1+gap+err)
    (bound : -(m+g) ≤ err ∧ err ≤ m+g)
    (disc : gap = 0 ∨ gap ≥ 2*(L-1) ∨ gap ≤ -2*(L-1))
    (lo : 0 ≤ D) (charge : gap > 0 → 11*(D-1) ≤ 20*(L-1)) :
    gap = 0 ∧ D ≤ 1+m+g := by omega

theorem port (n d D h : Int) (hn : 0 < n) (p : 0 ≤ d) (q : d ≤ n)
    (ok : Good n d D h) : min 0 (D-1) ≤ h := by
  unfold Good at ok
  apply Int.le_of_mul_le_mul_left _ hn
  by_cases hc : D-1 ≤ 0
  · rw [Int.min_eq_right hc]
    exact Int.le_trans (Int.mul_le_mul_of_nonpos_right q hc) ok
  · rw [Int.min_eq_left (show 0 ≤ D-1 by omega), Int.mul_zero]
    exact Int.le_trans (Int.mul_nonneg p (by omega)) ok

theorem excludeLarge (D h t f : Int) (hi : 4 ≤ D)
    (more : f < t) (eq : D = 1 - t + h) (hb : h ≤ f) : False := by omega

-- Integer discrimination in B, including the boundary D = 0.
theorem votes (n d D h : Int) (hn : 0 < n) (p : 0 ≤ d) (q : d < n)
    (small : 0 ≤ D ∧ D ≤ 2) (odd : h ≤ -1 ∨ h ≥ 1) :
    Good n d D h ↔ 1 ≤ h := by
  unfold Good
  have x := Int.mul_le_mul_of_nonneg_left (show -1 ≤ D-1 by omega) p
  have y := Int.mul_le_mul_of_nonneg_left (show D-1 ≤ 1 by omega) p
  constructor
  · intro hh
    rcases odd with he|he
    · have := Int.mul_le_mul_of_nonneg_left he (Int.le_of_lt hn)
      omega
    · exact he
  · intro he
    have := Int.mul_le_mul_of_nonneg_left he (Int.le_of_lt hn)
    omega

theorem andVote (x y : Int) (hx : x = -1 ∨ x = 1) (hy : y = -1 ∨ y = 1) :
    1 ≤ x+y-1 ↔ x = 1 ∧ y = 1 := by omega

-- 2E edge gates; constants have signed surplus 2E-4T+1.
theorem extract (D e E T pad edges consts : Int) (lo : 0 ≤ D)
    (eq : D = 1 + pad + edges + consts) (hp : pad ≤ 0)
    (he : edges ≤ 4*e - 2*E) (hc : consts ≤ 2*E-4*T+1)
    (simple : e ≤ T) : e = T ∧ D ≤ 2 := by omega

theorem realize (e E T : Int) (cl : e = T) :
    1 + 0 + (4*e-2*E) + (2*E-4*T+1) = 2 := by omega

-- Exact score feasibility including the possibility that positive gates defect.
def Feasible (e E T : Int) : Prop :=
  ∃ D pad edges consts : Int, 0 ≤ D ∧ D ≤ 2 ∧ D = 1 + pad + edges + consts ∧
    pad ≤ 0 ∧ edges ≤ 4*e-2*E ∧ consts ≤ 2*E-4*T+1

theorem threshold (e E T : Int) (cap : e ≤ T) : Feasible e E T ↔ e = T := by
  constructor
  · rintro ⟨D,p,x,c,h,_,eq,hp,hx,hc⟩
    exact (extract D e E T p x c h eq hp hx hc cap).1
  · intro h
    exact ⟨2,0,4*e-2*E,2*E-4*T+1,by decide,by decide,
      (realize e E T h).symm,by decide,Int.le_refl _,Int.le_refl _⟩

end Community

namespace Community

-- Bound the perturbation in a product when |u|,|v| ≤ r.
theorem perturb (x y u v r M : Int) (r0 : 0 ≤ r)
    (x0 : 0 ≤ x) (y0 : 0 ≤ y) (xb : x ≤ 20*M) (yb : y ≤ 20*M)
    (hu : -r ≤ u ∧ u ≤ r) (hv : -r ≤ v ∧ v ≤ r) :
    let B := 40*M*r+r*r;
    -B ≤ (x+u)*(y+v)-x*y ∧ (x+u)*(y+v)-x*y ≤ B := by
  have xa := Int.mul_le_mul_of_nonneg_left hv.1 x0
  have xc := Int.mul_le_mul_of_nonneg_left hv.2 x0
  have ya := Int.mul_le_mul_of_nonneg_left hu.1 y0
  have yc := Int.mul_le_mul_of_nonneg_left hu.2 y0
  have xx := Int.mul_le_mul_of_nonneg_right xb r0
  have yy := Int.mul_le_mul_of_nonneg_right yb r0
  have uv : -(r*r) ≤ u*v ∧ u*v ≤ r*r := by
    have e := Int.mul_le_mul_of_nonneg_left hu.1 r0
    have f := Int.mul_le_mul_of_nonneg_left hu.2 r0
    by_cases c : 0 ≤ u
    · have a := Int.mul_le_mul_of_nonneg_left hv.1 c
      have b := Int.mul_le_mul_of_nonneg_left hv.2 c
      rw [Int.mul_neg, Int.mul_comm u r] at a
      rw [Int.mul_comm u r] at b
      rw [Int.mul_neg] at e
      omega
    · have a := Int.mul_le_mul_of_nonpos_left (show u ≤ 0 by omega) hv.1
      have b := Int.mul_le_mul_of_nonpos_left (show u ≤ 0 by omega) hv.2
      rw [Int.mul_neg, Int.mul_comm u r] at a
      rw [Int.mul_comm u r] at b
      rw [Int.mul_neg] at e
      omega
  rw [Int.mul_neg] at xa ya
  have e : (x+u)*(y+v)-x*y = x*v+y*u+u*v := by grind
  have t : 40*M*r = 2*(20*M*r) := by grind
  dsimp only
  omega

theorem rounding (r M X Y a b : Int) (p : 0 < r) (s : M = 1000*r)
    (left : X*(M*M) - (40*M*r+r*r) ≤ a)
    (right : b ≤ Y*(M*M) + (40*M*r+r*r)) (ok : a ≤ b) : X ≤ Y := by
  apply Classical.byContradiction
  intro h
  have m0 : 0 < M := by omega
  have z := Int.mul_le_mul_of_nonneg_right (show Y+1 ≤ X by omega)
    (Int.le_of_lt (Int.mul_pos m0 m0))
  rw [Int.add_mul, Int.one_mul] at z
  have t : M*M = 1000000*(r*r) := by rw [s]; grind
  have u : 40*M*r = 40000*(r*r) := by rw [s]; grind
  have := Int.mul_pos p p
  omega

-- Counts of actual B gates, not an assumption of truthful reporting.
theorem exactCounts (D t E T e c pads edges constants : Int)
    (defC : c = 2*E - 4*T + 1) (lo : 0 ≤ D) (cap : e ≤ T)
    (parityT : t % 2 = 0) (ctrl : 2*pads ≤ t) (edge : edges ≤ 2*e)
    (const : 2*constants ≤ c + (if c < 0 then -c else c))
    (count : D = 1 + 2*(pads+edges+constants) - (t + 2*E + (if c < 0 then -c else c)))
    (strict : D = 0 → 2*pads = t ∧ edges = 2*e ∧ 2*constants = c + (if c < 0 then -c else c)) :
    D = 2 ∧ e = T := by
  by_cases h : D = 0
  · have := strict h
    omega
  · split at const <;> split at count <;> omega
end Community

namespace Community
-- If D = 0 the reverse test for A forces the same sign rule.
theorem tieA (n d h : Int) (hn : 0 < n) (p : 0 ≤ d) (q : d < n)
    (odd : h ≤ -1 ∨ h ≥ 1) :
    Good n d 0 (-h) ↔ h ≤ -1 := by
  have u := votes n d 0 (-h) hn p q (by omega) (by omega)
  rw [u]; omega

-- Completeness placement at surplus 2.
theorem place (n d h : Int) (hn : 0 < n) (p : 0 ≤ d) (q : d < n)
    (odd : h ≤ -1 ∨ h ≥ 1) :
    (1 ≤ h → Good n d 2 h) ∧ (h ≤ -1 → Good n d (-2) (-h)) := by
  constructor
  · exact (votes n d 2 h hn p q (by omega) odd).mpr
  · intro he
    have := (tieA n d h hn p q odd).mpr he
    unfold Good at *
    omega

-- In the all-on-one-side nominal cases U sees all but <= 2 of
-- the small part. The remaining exceptional triple is seen by P0.
theorem smallPart (s l u : Int) (hs : s ≥ 2) (hl : s-l ≤ 2)
    (ha : s = 2 → l ≥ 1) (hb : s = 3 → l ≥ 2 ∨ u ≥ 2) :
    2*l ≥ s ∨ 3*u ≥ 2*s := by omega

theorem oppositePort (D m g L h : Int) (s : 100*(m+g+1) ≤ L)
    (lo : 0 ≤ D) (hi : D ≤ 1+m+g) (mg : 0 ≤ m ∧ 0 ≤ g)
    (sep : (h ≤ -(L-1)+g ∧ min 0 (D-1) ≤ h) ∨
           (h ≥ L-1-g ∧ min 0 (-D-1) ≤ -h)) : False := by omega
end Community
#print axioms Community.ratio
#print axioms Community.twins
#print axioms Community.cores
#print axioms Community.orient
#print axioms Community.cost
#print axioms Community.bulk
#print axioms Community.port
#print axioms Community.excludeLarge
#print axioms Community.votes
#print axioms Community.andVote
#print axioms Community.extract
#print axioms Community.realize
#print axioms Community.threshold
#print axioms Community.perturb
#print axioms Community.rounding
#print axioms Community.exactCounts
#print axioms Community.tieA
#print axioms Community.place
#print axioms Community.smallPart
#print axioms Community.oppositePort

namespace Community.Lift

-- The internal denominator excludes the vertex being tested.
theorem leaf (inside : Nat) (h : 1 ≤ inside) (cross : 1 * inside ≤ 0) :
    False := by omega

theorem separate (outside same hits : Nat) (hne : 0 < outside)
    (miss : hits < same) (valid : outside * same ≤ hits * outside) : False := by
  have h := Nat.mul_lt_mul_of_pos_right miss hne
  rw [Nat.mul_comm outside same] at valid
  exact (Nat.not_le_of_lt h) valid

theorem noCrossing (n inside outside hits across : Nat)
    (big : n*n + 1 ≤ inside) (small : outside ≤ n)
    (low : 1 ≤ across) (high : hits ≤ n)
    (valid : across * inside ≤ hits * outside) : False := by
  have h := Nat.mul_le_mul low big
  have g := Nat.mul_le_mul high small
  rw [Nat.one_mul] at h
  omega

theorem extend (n inside hits : Nat)
    (bound : inside ≤ n) (pos : 1 ≤ hits) :
    1 * inside ≤ hits * (n*n + 1) := by
  have h : n ≤ n*n + 1 := by
    cases n with
    | zero => simp
    | succ n =>
      have hp := Nat.mul_le_mul_left (n+1) (Nat.succ_le_succ (Nat.zero_le n))
      rw [Nat.mul_one] at hp
      exact Nat.le_trans hp (Nat.le_succ _)
  exact Nat.mul_le_mul pos (Nat.le_trans bound h)

end Community.Lift
#print axioms Community.Lift.leaf
#print axioms Community.Lift.separate
#print axioms Community.Lift.noCrossing
#print axioms Community.Lift.extend
