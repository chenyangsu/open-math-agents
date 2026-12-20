import Mathlib

/-!
# Homogeneous Carnot group, its Lie algebra and Carnot-Caratheodory ball
Source: https://mathoverflow.net/questions/396196

What is stated:
Let X = (X_1, ..., X_m) be smooth vector fields on R^n (n >= 1) satisfying:
(H1) There is a dilation structure delta_t(x) = (t^(alpha_1) x_1, ..., t^(alpha_n) x_n)
with integer weights 1 = alpha_1 <= ... <= alpha_n and homogeneous dimension
Q = alpha_1 + ... + alpha_n such that X_j(f o delta_t) = t (X_j f) o delta_t
for all t > 0, smooth f : R^n -> R, and j = 1, ..., m.
(H2) Hormander's rank condition at 0: dim {Y(0) : Y in Lie(X)} = n, where Lie(X)
is the smallest Lie subalgebra of smooth vector fields on R^n containing X_1, ..., X_m.
Then dim(Lie(X)) = n if and only if there exists a constant C > 0 such that
|B(x, r)| = C r^Q for all x in R^n and all r > 0, where B(x, r) is the
Carnot-Caratheodory ball {y : d_X(y, x) < r} and |.| is n-dimensional Lebesgue measure.

Reading choices:
- Smoothness is ContDiff R (top : ENat), i.e. C^infty.
- Lie(X) is defined as the smallest R-subspace of vector fields containing X_1, ..., X_m
  and closed under the vector-field Lie bracket [Y, Z](x) = DZ(x)(Y(x)) - DY(x)(Z(x)).
  Since each X_j is smooth and smooth vector fields are closed under the Lie bracket,
  this coincides with the smallest Lie subalgebra of X(R^n) containing X_1, ..., X_m.
- The Carnot-Caratheodory distance d_X is defined in ENNReal as the infimum of durations
  T >= 0 of piecewise-differentiable X-subunit curves from x to y, and B(x, r) is
  {y | d_X(y, x) < r}.
-/

namespace OMA.S_mo_396196

/-- Non-isotropic dilation delta_t(x) = (t^(alpha_1) x_1, ..., t^(alpha_n) x_n). -/
def dilation {n : ℕ} (α : Fin n → ℕ) (t : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => t ^ (α i) * x i

/-- Action of a vector field V on a scalar function f at x: (V f)(x) = Df(x)(V(x)). -/
noncomputable def applyVF {n : ℕ} (V : (Fin n → ℝ) → (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (V x)

/-- Lie bracket of vector fields on R^n: [Y, Z](x) = DZ(x)(Y(x)) - DY(x)(Z(x)). -/
noncomputable def lieBracket {n : ℕ}
    (Y Z : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : Fin n → ℝ :=
  fderiv ℝ Z x (Y x) - fderiv ℝ Y x (Z x)

/-- The smallest Lie subalgebra of vector fields on R^n containing X_1, ..., X_m. -/
noncomputable def lieAlg {n m : ℕ}
    (X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)) :
    Submodule ℝ ((Fin n → ℝ) → (Fin n → ℝ)) :=
  sInf {S : Submodule ℝ ((Fin n → ℝ) → (Fin n → ℝ)) |
    (∀ j : Fin m, X j ∈ S) ∧
    (∀ Y ∈ S, ∀ Z ∈ S, lieBracket Y Z ∈ S)}

/-- A differentiable X-subunit segment of a curve gamma on [a, b]. -/
def IsSubunitSegment {n m : ℕ}
    (X : Fin m → (Fin n → ℝ) → (Fin n → ℝ))
    (γ : ℝ → (Fin n → ℝ)) (a b : ℝ) : Prop :=
  a ≤ b ∧ ∀ s ∈ Set.Icc a b, ∃ u : Fin m → ℝ,
    (∑ j : Fin m, (u j) ^ 2 ≤ 1) ∧
    HasDerivWithinAt γ (∑ j : Fin m, u j • X j (γ s)) (Set.Icc a b) s

/-- Existence of a piecewise-differentiable X-subunit curve from x to y of duration T. -/
def IsSubunitCurve {n m : ℕ}
    (X : Fin m → (Fin n → ℝ) → (Fin n → ℝ))
    (x y : Fin n → ℝ) (T : ℝ) : Prop :=
  0 ≤ T ∧ ∃ (γ : ℝ → (Fin n → ℝ)) (k : ℕ) (t : Fin (k + 1) → ℝ),
    γ 0 = x ∧ γ T = y ∧
    t 0 = 0 ∧ t (Fin.last k) = T ∧
    (∀ p : Fin k, IsSubunitSegment X γ (t p.castSucc) (t p.succ))

/-- The Carnot-Caratheodory distance d_X(x, y) in ENNReal. -/
noncomputable def ccDist {n m : ℕ}
    (X : Fin m → (Fin n → ℝ) → (Fin n → ℝ))
    (x y : Fin n → ℝ) : ENNReal :=
  sInf {d : ENNReal | ∃ T : ℝ, IsSubunitCurve X x y T ∧ d = ENNReal.ofReal T}

/-- The open Carnot-Caratheodory ball B(x, r) = {y : d_X(y, x) < r}. -/
def ccBall {n m : ℕ}
    (X : Fin m → (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  {y : Fin n → ℝ | ccDist X y x < ENNReal.ofReal r}

theorem main :
    ∀ (n m : ℕ) (hn : 0 < n) (α : Fin n → ℕ),
      α ⟨0, hn⟩ = 1 →
      Monotone α →
      ∀ (X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)),
        (∀ j : Fin m, ContDiff ℝ (⊤ : ℕ∞) (X j)) →
        (∀ (j : Fin m) (t : ℝ), 0 < t →
          ∀ (f : (Fin n → ℝ) → ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
          ∀ x : Fin n → ℝ,
            applyVF (X j) (f ∘ dilation α t) x =
              t * applyVF (X j) f (dilation α t x)) →
        Module.finrank ℝ
          (Submodule.span ℝ {v : Fin n → ℝ | ∃ Y ∈ lieAlg X, Y 0 = v}) = n →
        (Module.finrank ℝ (lieAlg X) = n ↔
          ∃ C : ℝ, 0 < C ∧
            ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r →
              MeasureTheory.volume (ccBall X x r) =
                ENNReal.ofReal (C * r ^ (∑ i : Fin n, α i))) := by
  sorry

end OMA.S_mo_396196
