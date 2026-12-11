/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoFlagDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputOriginalHeight
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ResidualConicLines
import Mathlib.Algebra.Polynomial.Derivative

/-! The double hyperplane in the cubic section in singular codimension two.
Its reduced singular set recovers the original quadric span. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n R : ℕ}

/-- The derivative of the actual hyperplane section along any tangent
direction, including directions outside the repeated factor. -/
theorem doubleLinearSection_polar {F : Poly k n} {H : Submodule k (Vec k n)}
    {z u : Vec k n →ₗ[k] k} (sectionEq : ∀ x∈H, eval x F=(z x)^2*u x)
    {x v : Vec k n} (hx : x∈H) (hv : v∈H) :
    eval x (polar F v)=2*z x*z v*u x+(z x)^2*u v := by
  obtain ⟨p,ev,slope⟩ := affineLine_polar_evaluation F x v
  let line (l : Vec k n →ₗ[k] k) : Polynomial k := Polynomial.C (l x)+Polynomial.X*Polynomial.C (l v)
  have eq : p=(line z)^2*line u := by
    apply Polynomial.funext
    intro a
    rw [ev,sectionEq _ (H.add_mem hx (H.smul_mem _ hv))]
    simp [line]
    ring
  have slopeLine (l : Vec k n →ₗ[k] k) : (line l).derivative=Polynomial.C (l v) := by
    simp [line,Polynomial.derivative_add,Polynomial.derivative_mul]
  have derivative := (slope 0).symm
  rw [eq,pow_two,Polynomial.derivative_mul,Polynomial.derivative_mul,slopeLine,slopeLine] at derivative
  simp [line] at derivative
  linear_combination derivative

/-- The span `S` is exactly the singular set of the section in `H`.
At any point off `S` where a linear tangential factor is nonzero the
section is regular or nonvanishing; the statement includes a pure cube. -/
theorem codimTwoFlag_doubleFactor {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R)
    (width : finrank k S+1=finrank k H) (nonzero : ∃ x∈H, eval x F≠0) :
    ∃ (z u : Vec k n →ₗ[k] k) (p : Vec k n), p∈H ∧ z p=1 ∧ H ⊓ z.ker=S ∧
      (∀ x∈H, eval x F=(z x)^2*u x) ∧
      (S : Set (Vec k n))={x | x∈H ∧ ∀ v∈H, eval x (polar F v)=0} := by
  obtain ⟨p,z,ph,zp,ker⟩ := relativeHyperplane_equation flag.2.1 width
  obtain ⟨U,linear,values⟩ := cubic_sectionDoubleFactor hom H z p ph zp
    (fun a ha v hv ↦ normalFlag_sectionTangents flag (ker ▸ ha) hv)
  obtain ⟨a,form⟩ := homogeneous_one linear
  let u := dotProductEquiv k (Fin n) a
  have sectionEq (x) (hx : x∈H) : eval x F=(z x)^2*u x := by
    rw [values x hx,form]
    simp [u,linForm,dotProduct]
  refine ⟨z,u,p,ph,zp,ker,sectionEq,Set.ext fun x ↦ ⟨fun hx ↦ ⟨flag.2.1 hx,
    fun v hv ↦ normalFlag_sectionTangents flag hx hv⟩,?_⟩⟩
  rintro ⟨hx,sing⟩
  apply ker ▸ (show x∈H ⊓ z.ker from ⟨hx,?_⟩)
  change z x=0
  by_contra off
  have self := (doubleLinearSection_polar sectionEq hx hx).symm.trans (sing x hx)
  have killed : u x=0 := by
    apply (mul_eq_zero.mp (show (3:k)*(z x)^2*u x=0 by linear_combination self)).resolve_left
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ off)
  obtain ⟨v,hv,nv⟩ := nonzero
  have test := (doubleLinearSection_polar sectionEq hx hv).symm.trans (sing v hv)
  rw [killed,mul_zero,zero_add] at test
  exact nv ((sectionEq v hv).trans (mul_eq_zero_of_right _ ((mul_eq_zero.mp test).resolve_left (pow_ne_zero _ off))))

/-- The span and the radical of the transverse quadric descend over
the original characteristic-zero field in the double-factor case. -/
theorem codimTwoFlag_groundSpaces {K : Type} [Field K] [CharZero K] {F : Poly K n}
    (geo : geoForm 3 F) {H : Submodule K (Vec K n)} {A S : Submodule (Alg K) (Vec (Alg K) n)}
    (flag : normalFlag (geometric F) A S (baseSpace H) R) (width : finrank (Alg K) S+2=n) :
    baseSpace (planeFieldPoints K S)=S ∧ baseSpace (planeFieldPoints K A)=A := by
  have h := flag.2.2.1
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  obtain ⟨_,_,_,_,_,_,_,intrinsic⟩ := codimTwoFlag_doubleFactor (geo.1.map _) flag (by omega)
    (irreducibleCubic_properHyperplane _ (geo.1.map _) geo.2 _ (by omega))
  exact intrinsicNormalFlag_descends geo.1 flag intrinsic

end DimensionGrowth
