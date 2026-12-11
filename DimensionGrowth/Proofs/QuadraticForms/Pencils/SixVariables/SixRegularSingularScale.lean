/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayTangentSum

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularPencilCentre
public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticGaussScaling

/-! Tangent integration along a nonzero ray in the two normal coordinates.
The quadratic member can be singular. When the two linear twists descend to
its quotient the three scale coefficients are obtained using arbitrary lifts. -/

@[expose] public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.SixRegular
variable {k : Type} [Field k] [Fintype k]

/-- The unnormalized sum on the six tangent coordinates at one centre. -/
def rayTangentSum (ψ : AddChar k ℂ) (F : Poly k 8) (q : Vec k 2) (σ t : k)
    (v : Vec k 6) (l : Vec k 2) : ℂ :=
  ∑ x : Vec k 6, ψ (σ*eval (Fin.append x (t • q)) F + dot v x + dot l (t • q))

/-- A nonzero restriction of the actual linear twist to the radical kills
this slice, for every value of the normal frequencies. -/
theorem rayTangent_offRadical (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (P : Pencil k 6) {F : Poly k 8} (model : ∀ x u,eval (Fin.append x u) F =
      quad (P.matrix u) x + dot (fun i ↦ eval u (P.b i)) x + eval u P.C)
    (q : Vec k 2) (σ t : k) (v : Vec k 6) (l : Vec k 2)
    (bad : ∃ w,(P.matrix q) *ᵥ w=0 ∧ dot ((σ*t^2) • (fun i ↦ eval q (P.b i)) + v) w≠0) :
    rayTangentSum ψ F q σ t v l = 0 := by
  exact Pencil.rayTangent_offRadical ψ nt odd P model q σ t v l bad

/-- At a free scale both twists have lifts under the singular member.
The reciprocal coefficient is the quadratic value on the quotient, also at
rank four. The quadratic character has the parity of the actual rank. -/
theorem rayTangent_freeScale (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (P : Pencil k 6) {F : Poly k 8} (model : ∀ x u,eval (Fin.append x u) F =
      quad (P.matrix u) x + dot (fun i ↦ eval u (P.b i)) x + eval u P.C)
    (q : Vec k 2) {σ t : k} (nz : σ*t≠0) (v : Vec k 6) (l : Vec k 2) (b y : Vec k 6)
    (liftB : (P.matrix q) *ᵥ b = fun i ↦ eval q (P.b i)) (liftV : (P.matrix q) *ᵥ y=v) :
    rayTangentSum ψ F q σ t v l =
      ψ (σ*t^3*(eval q P.C - quad (P.matrix q) b/4) +
        t*(dot l q - dot b v/2) - quad (P.matrix q) y/(4*(σ*t))) *
      ((quadraticChar k (σ*t):ℂ)^(P.matrix q).rank * SixRegularPencil.gauss ψ P q) := by
  exact Pencil.rayTangent_freeScale ψ nt odd P model q nz v l b y liftB liftV

/-- Unless both frequency equations already hold at U=0, at most two
values of U can kill the linear and reciprocal scale coefficients. Here
A*y is the original tangent frequency and A*d its increment along U. -/
theorem rayTangent_exceptionalScalars (P : Pencil k 6) (q : Vec k 2) (b y d : Vec k 6)
    (l e : Vec k 2) (outside : dot l q - dot b ((P.matrix q) *ᵥ y)/2 ≠ 0 ∨ quad (P.matrix q) y ≠ 0) :
    (univ.filter fun u : k ↦
      dot (u • e+l) q - dot b ((P.matrix q) *ᵥ (u • d+y))/2=0 ∧
      quad (P.matrix q) (u • d+y)=0).card ≤ 2 := by
  exact Pencil.rayTangent_exceptionalScalars P q b y d l e outside

end DimensionGrowth.SixRegular
