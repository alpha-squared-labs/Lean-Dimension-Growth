/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.GeometricBinarySection
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryQuotientFieldModel
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! A geometric squarefree binary section has a finite field model
with the same kernel. Squarefreeness is checked over its own closure. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

/-- Squarefreeness over an extension reflects to the coefficient field.
A nonunit polynomial retains its nonzero degree or zero constant term. -/
theorem mvSquarefree_of_map {k L ι : Type} [Field k] [Field L] (φ : k →+* L) {G : MvPolynomial ι k}
    (sq : Squarefree (MvPolynomial.map φ G)) : Squarefree G := by
  intro h div
  have unit : IsUnit (MvPolynomial.map φ h) := sq _ (by simpa only [map_mul] using map_dvd (MvPolynomial.map φ) div)
  obtain ⟨nonzero,deg⟩ := MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp unit
  apply MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mpr
  rw [coeff_map] at nonzero
  exact ⟨isUnit_iff_ne_zero.mpr ((map_ne_zero φ).mp nonzero.ne_zero),
    by simpa only [MvPolynomial.totalDegree,support_map_of_injective _ φ.injective] using deg⟩

theorem squarefreeSection_finiteModel {K : Type} [Field K] {n : ℕ} (F : Poly K n)
    (S H : Submodule (Alg K) (Vec (Alg K) n)) (binary : binarySquarefreeOn (geometric F) S H) :
    ∃ E : IntermediateField K (Alg K), FiniteDimensional K E ∧ Normal K E ∧
      planeFieldExtension (Alg K) (planeFieldPoints E S) = S ∧
      planeFieldExtension (Alg K) (planeFieldPoints E H) = H ∧
      binarySquarefreeOn (MvPolynomial.map (algebraMap K E) F) (planeFieldPoints E S) (planeFieldPoints E H) := by
  classical
  obtain ⟨f,G,sur,sq,hom,nz,kf,value⟩ := binary
  obtain ⟨B,v,bx,vax⟩ := binaryQuotient_frameData f sur
  let extras : (Fin 2 × Fin n) ⊕ (Fin 2 × Fin n) ⊕ G.support → Alg K :=
    Sum.elim (fun t ↦ B t.1 t.2) (Sum.elim (fun t ↦ v t.1 t.2) (fun m ↦ G.coeff m.val))
  obtain ⟨E,fd,normal,mem,spaces⟩ := commonField_geometricPlanes K (fun j : Fin 2 ↦ ![S,H] j) extras
  have se : planeFieldExtension (Alg K) (planeFieldPoints E S) = S := spaces 0
  have he : planeFieldExtension (Alg K) (planeFieldPoints E H) = H := spaces 1
  refine ⟨E,fd,normal,se,he,?_⟩
  let φ := E.val.toRingHom
  obtain ⟨f₀,sur₀,ker₀,ev₀⟩ := binaryQuotient_overField E f kf B v bx vax
    (fun i j ↦ mem (.inl (i,j))) (fun i j ↦ mem (.inr (.inl (i,j))))
  let G₀ : Poly E 2 := ∑ m : G.support, monomial m.val (⟨G.coeff m.val,mem (.inr (.inr m))⟩ : E)
  have eq : MvPolynomial.map φ G₀ = G := by
    simp only [G₀,map_sum,map_monomial]
    exact (Finset.sum_coe_sort G.support (fun m ↦ monomial m (G.coeff m))).trans G.as_sum.symm
  let ψ : Alg E →ₐ[E] Alg K := IsAlgClosed.lift
  have bc : MvPolynomial.map ψ.toRingHom (geometric G₀) = G := by
    change MvPolynomial.map ψ.toRingHom (MvPolynomial.map (algebraMap E (Alg E)) G₀) = G
    rw [MvPolynomial.map_map,show ψ.toRingHom.comp (algebraMap E (Alg E)) = φ from RingHom.ext ψ.commutes,eq]
  have sg : Squarefree G := mvSquarefree_of_map (algebraMap _ (Alg (Alg K))) sq
  have nhom : G₀.IsHomogeneous 3 := by
    intro m hm
    apply hom
    rw [← eq,coeff_map]; exact (map_ne_zero φ).mpr hm
  have natural : MvPolynomial.map φ (MvPolynomial.map (algebraMap K E) F) = geometric F := by
    rw [MvPolynomial.map_map,show φ.comp (algebraMap K E) = algebraMap K (Alg K) from RingHom.ext E.val.commutes]; rfl
  refine ⟨f₀,G₀,sur₀,mvSquarefree_of_map ψ.toRingHom (bc.symm ▸ sg),nhom,fun zero ↦ nz (eq.symm.trans
    (zero ▸ map_zero _)),ker₀,?_⟩
  intro x
  apply φ.injective
  rw [MvPolynomial.map_eval,MvPolynomial.map_eval,natural,eq]
  exact (value ⟨extendVec φ x.val,x.property⟩).trans (congrArg (fun w ↦ eval w G) (ev₀ x).symm)

/-- The section and hyperplane may be arbitrary planes over the algebraic
closure; no descent or common field is supplied as an extra assumption. -/
theorem geometricSquarefree_overClosure (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (S H : Submodule (Alg K) (Vec (Alg K) n)),
      F.IsHomogeneous 3 → S ≤ H → finrank (Alg K) H + 1 = n → binarySquarefreeOn (geometric F) S H →
      geometricPlaneHeight K S ≤ C*coeffHeight F^(2/3:ℝ)*geometricPlaneHeight K H := by
  obtain ⟨C,pos,bound⟩ := geometricSquarefreeBinaryHeight K n
  refine ⟨C,pos,?_⟩
  intro F S H hom sh dim sq
  obtain ⟨E,fd,_,se,he,reduced⟩ := squarefreeSection_finiteModel F S H sq
  let _ : FiniteDimensional K E := fd
  let _ : NumberField E := NumberField.of_module_finite K E
  have dim₀ : finrank E (planeFieldPoints E H) = finrank (Alg K) H :=
    (planeFieldExtension_finrank (L := Alg K) (planeFieldPoints E H)).symm.trans
      (congrArg (fun W : Submodule (Alg K) (Vec (Alg K) n) ↦ finrank (Alg K) W) he)
  rw [geometricPlaneHeight_eq S E se,geometricPlaneHeight_eq H E he]
  exact bound E F _ _ hom (fun _ h ↦ sh h) (dim₀ ▸ dim) reduced

end DimensionGrowth
