/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputCoordinates
import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.DenominatorPoles
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines

/-! Original heights, dimensions and the integral equation for the specified positive hyperplane
in the quadric-span count in effective rank at least ten. A single scalar rescales the
coefficients and preserves both the rational and geometric vertices. -/

public noncomputable section
open Module MvPolynomial NumberField
namespace DimensionGrowth

variable {K : Type} [Field K] {n : ℕ}

private theorem groundPlane_eq_of_baseSpace {U V : Submodule K (Vec K n)} (eq : baseSpace U=baseSpace V) :
    U=V :=
  (rationalPart_baseSpace U).symm.trans ((congrArg rationalPart eq).trans (rationalPart_baseSpace V))

/-- The height estimate is valid for the prescribed positive hyperplane
and its entire section vertex. Three binary quadratic coefficients give
the dimension lower bound on which the short-plane count depends. -/
theorem positiveFlag_prescribedHeight (flags : Claim.descendedQuadricFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ (F : Poly K n) (H : Submodule K (Vec K n)),
      geoForm 3 F → 8 ≤ effective F → singularCodim F 3 → quadricSpan F →
      positiveBinaryFlag (geometric F) (baseSpace H) →
      let E := sectionVertexSpace F H
      invariantSection F H E ∧ n ≤ finrank K E+6 ∧
        max (planeHeight H) (planeHeight E) ≤ C*(coeffHeight F)^A := by
  obtain ⟨C,A,hC,hA,choose⟩ := flags.2 K n
  refine ⟨C,A,hC,hA,?_⟩
  intro F H geo eff cod span pos E
  obtain ⟨J,U,dim,vertex,_,bound,unique⟩ := choose F geo eff cod span
  obtain ⟨D,S,R,normal,size,rk,_⟩ := pos
  have same := groundPlane_eq_of_baseSpace (unique D S (baseSpace H) R size rk normal)
  subst J
  have base : baseSpace E=sectionVertexSpace (geometric F) (baseSpace H) := sectionVertex_baseChange F geo.1 H
  have eq : U=E := groundPlane_eq_of_baseSpace (Submodule.ext fun x ↦ by
    rw [base]
    exact Set.ext_iff.mp vertex x)
  obtain ⟨P⟩ := normalFlag_binaryOutputCoordinates (geo.1.map _) normal
    (show finrank (Alg K) S+2=finrank (Alg K) (baseSpace H) by rw [baseSpace_finrank]; omega)
  have r := P.rank_add_vertex
  change finrank (Alg K) P.output.range +
    finrank (Alg K) (S ⊓ sectionVertexSpace (geometric F) (baseSpace H) : Submodule (Alg K) _) =
      finrank (Alg K) S at r
  have three := P.output.range.finrank_le.trans_eq (finrank_fin_fun (Alg K))
  have ker := Submodule.finrank_mono (inf_le_right :
    S ⊓ sectionVertexSpace (geometric F) (baseSpace H) ≤ sectionVertexSpace (geometric F) (baseSpace H))
  have kerBound := ker.trans_eq
    ((congrArg (fun W : Submodule (Alg K) (Vec (Alg K) n) ↦ finrank (Alg K) W) base).symm.trans
      (baseSpace_finrank E))
  exact ⟨sectionVertex_invariant F H dim,by omega,eq ▸ bound⟩

private theorem polar_scale (u : Kˣ) (F : Poly K n) (x : Vec K n) :
    polar ((u:K) • F) x=C (u:K)*polar F x := by
  simp only [polar,smul_eq_C_mul,pderiv_C_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Rescaling the original cubic does not change any polar test or
the original integral zero set. -/
theorem positiveFlag_scaleData [NumberField K] (u : Kˣ) (F : Poly K n) (H : Submodule K (Vec K n))
    (geo : geoForm 3 F) (cod : singularCodim F 3) (pos : positiveBinaryFlag (geometric F) (baseSpace H)) :
    let g := (u:K) • F
    geoForm 3 g ∧ effective g=effective F ∧ singularCodim g 3 ∧
      positiveBinaryFlag (geometric g) (baseSpace H) ∧ sectionVertexSpace g H=sectionVertexSpace F H ∧
      (∀ T, shortFree g T ↔ shortFree F T) ∧ ∀ B, zeroBox g B=zeroBox F B := by
  intro g
  let a := Units.map (algebraMap K (Alg K)).toMonoidHom u
  have changeField : geometric g=(a:Alg K) • geometric F := by
    simp only [g,geometric,smul_eq_C_mul,map_mul,MvPolynomial.map_C]
    rfl
  have same : vertex g=vertex F := by
    ext v
    change polar ((u:K) • F) v=0 ↔ polar F v=0
    rw [polar_scale]
    simp [u.ne_zero]
  have dim : effective g=effective F := by
    obtain ⟨gf,rg⟩ := vertex_kernel_rank g
    obtain ⟨ff,rf⟩ := vertex_kernel_rank F
    have eq := SetLike.coe_injective (gf.symm.trans (same.trans ff))
    rw [eq] at rg
    omega
  have singular : singularCone (geometric g)=singularCone (geometric F) := by
    rw [changeField]
    ext x
    simp [singularCone,smul_eq_C_mul,a.ne_zero]
  obtain ⟨D,S,R,flag,size,rk,v,hv,x,hx,nonzero⟩ := pos
  have remains : eval x (polar ((a:Alg K) • geometric F) v) ≠ 0 := by
    rw [polar_scale a,map_mul,eval_C]
    exact mul_ne_zero a.ne_zero nonzero
  have irreducible : Irreducible (geometric g) := by
    rw [changeField,smul_eq_C_mul]
    exact (irreducible_isUnit_mul (a.isUnit.map C)).mpr geo.2
  have homogeneous : g.IsHomogeneous 3 := by
    rw [show g=(u:K) • F from rfl,smul_eq_C_mul]
    exact geo.1.C_mul _
  refine ⟨⟨homogeneous,irreducible⟩,
    dim,?_,changeField ▸ ⟨D,S,R,quadricHeight_normalFlag_scale a _ flag,size,rk,v,hv,x,hx,remains⟩,
    sectionVertexSpace_scale u F H,?_,?_⟩
  · simpa only [singularCodim,singular] using cod
  · intro T
    simp only [shortFree,same]
  · intro B
    ext z
    simp [zeroBox,g,smul_eq_C_mul,u.ne_zero]

/-- The balanced representative and its coefficient rescaling, on the same
prescribed hyperplane. Both are chosen before selecting the residue primes. -/
theorem positiveFlag_integralRepresentative_withScale (K : Type) [Field K] [NumberField K] :
    ∃ c ≥ (1:ℝ), ∀ (n : ℕ) (F : Poly K n) (H : Submodule K (Vec K n)), geoForm 3 F →
      singularCodim F 3 → positiveBinaryFlag (geometric F) (baseSpace H) →
      ∃ (Q : Poly (𝓞 K) n) (u : Kˣ), let g := MvPolynomial.map (algebraMap (𝓞 K) K) Q
        g=(u:K) • F ∧ geoForm 3 g ∧ effective g=effective F ∧ singularCodim g 3 ∧
        positiveBinaryFlag (geometric g) (baseSpace H) ∧ sectionVertexSpace g H=sectionVertexSpace F H ∧
        (∀ T, shortFree g T ↔ shortFree F T) ∧ (∀ B, zeroBox g B=zeroBox F B) ∧
        largeCoefficients g (c*coeffHeight F) ∧ coeffHeight g=coeffHeight F := by
  obtain ⟨c,one,balance⟩ := cubicFrame_balanceCoefficients K
  refine ⟨c,one,?_⟩
  intro n F H geo cod pos
  obtain ⟨u,width⟩ := balance n F
  obtain ⟨good,rank,dimension,positive,vertex,free,zeros⟩ := positiveFlag_scaleData u F H geo cod pos
  obtain ⟨Q,eq,_,_⟩ := integralFormModel _ good.1
    (one_le_mul_of_one_le_of_one_le one (Height.one_le_mulHeight _)) width
  refine ⟨Q,u,?_⟩
  dsimp only
  rw [eq]
  exact ⟨rfl,good,rank,dimension,positive,vertex,free,zeros,width,Finsupp.mulHeight_smul F.coeff u.ne_zero⟩

/-- A balanced integral representative on the same flag. The dilation
is chosen over K before the cubic, its ambient dimension or its height. -/
theorem positiveFlag_integralRepresentative (K : Type) [Field K] [NumberField K] :
    ∃ c ≥ (1:ℝ), ∀ (n : ℕ) (F : Poly K n) (H : Submodule K (Vec K n)), geoForm 3 F →
      singularCodim F 3 → positiveBinaryFlag (geometric F) (baseSpace H) →
      ∃ Q : Poly (𝓞 K) n, let g := MvPolynomial.map (algebraMap (𝓞 K) K) Q
        geoForm 3 g ∧ effective g=effective F ∧ singularCodim g 3 ∧
        positiveBinaryFlag (geometric g) (baseSpace H) ∧ sectionVertexSpace g H=sectionVertexSpace F H ∧
        (∀ T, shortFree g T ↔ shortFree F T) ∧ (∀ B, zeroBox g B=zeroBox F B) ∧
        largeCoefficients g (c*coeffHeight F) ∧ coeffHeight g=coeffHeight F := by
  obtain ⟨c,hc,models⟩ := positiveFlag_integralRepresentative_withScale K
  refine ⟨c,hc,?_⟩
  intro n F H geo cod flag
  obtain ⟨Q,_,_,data⟩ := models n F H geo cod flag
  exact ⟨Q,data⟩

end DimensionGrowth
