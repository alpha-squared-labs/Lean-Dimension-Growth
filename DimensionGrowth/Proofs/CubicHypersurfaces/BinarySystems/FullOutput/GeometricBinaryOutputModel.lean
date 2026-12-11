/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.GeometricBinaryOutput
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryQuotientFieldModel
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-! Descent of a geometric binary output to a finite field containing
the two quotient rows, the covector and the nonsingular quadratic form. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

theorem binaryOutput_finiteModel {K : Type} [Field K] {n : ℕ} (F : Poly K n)
    (D S H : Submodule (Alg K) (Vec (Alg K) n)) (flag : oneBinaryOutput (geometric F) D S H) :
    ∃ E : IntermediateField K (Alg K), FiniteDimensional K E ∧ Normal K E ∧
      planeFieldExtension (Alg K) (planeFieldPoints E D) = D ∧
      planeFieldExtension (Alg K) (planeFieldPoints E S) = S ∧
      planeFieldExtension (Alg K) (planeFieldPoints E H) = H ∧
      oneBinaryOutput (MvPolynomial.map (algebraMap K E) F) (planeFieldPoints E D)
        (planeFieldPoints E S) (planeFieldPoints E H) := by
  classical
  obtain ⟨ds,sh,dim,f,u,Q,sur,nu,sym,nQ,kf,ku,pol⟩ := flag
  obtain ⟨B,v,bx,vax⟩ := binaryQuotient_frameData f sur
  obtain ⟨g,extension⟩ := u.exists_extend
  let b := (dotProductEquiv (Alg K) (Fin n)).symm g
  have bval (x : S) : dot b x.val = u x :=
    (DFunLike.congr_fun (dotProductEquiv (Alg K) _ |>.apply_symm_apply g) x.val).trans (DFunLike.congr_fun extension x)
  obtain ⟨z,nz⟩ : ∃ z : S, u z ≠ 0 := not_forall.mp (fun zero ↦ nu (LinearMap.ext zero))
  let extras : (Fin 2 × Fin n) ⊕ (Fin 2 × Fin n) ⊕ (Fin 2 × Fin 2) ⊕ Fin n ⊕ Fin n → Alg K :=
    Sum.elim (fun t ↦ B t.1 t.2) (Sum.elim (fun t ↦ v t.1 t.2) (Sum.elim (fun t ↦ Q t.1 t.2) (Sum.elim b z.val)))
  obtain ⟨E,fd,normal,mem,spaces⟩ := commonField_geometricPlanes K (fun j : Fin 3 ↦ ![D,S,H] j) extras
  have de : planeFieldExtension (Alg K) (planeFieldPoints E D) = D := spaces 0
  have se : planeFieldExtension (Alg K) (planeFieldPoints E S) = S := spaces 1
  have he : planeFieldExtension (Alg K) (planeFieldPoints E H) = H := spaces 2
  refine ⟨E,fd,normal,de,se,he,?_⟩
  let φ := E.val.toRingHom
  obtain ⟨f₀,sur₀,ker₀,ev₀⟩ := binaryQuotient_overField E f kf B v bx vax
    (fun i j ↦ mem (.inl (i,j))) (fun i j ↦ mem (.inr (.inl (i,j))))
  let q := Matrix.of fun i j ↦ (⟨Q i j,mem (.inr (.inr (.inl (i,j))))⟩ : E)
  let b₀ (j : Fin n) : E := ⟨b j,mem (.inr (.inr (.inr (.inl j))))⟩
  let u₀ := (dotProductEquiv E _ b₀).comp (planeFieldPoints E S).subtype
  let z₀ : planeFieldPoints E S := ⟨fun j ↦ ⟨z.val j,mem (.inr (.inr (.inr (.inr j))))⟩,z.property⟩
  have uv (x : planeFieldPoints E S) : φ (u₀ x) = u ⟨extendVec φ x.val,x.property⟩ := by
    rw [← bval ⟨extendVec φ x.val,x.property⟩]
    exact φ.map_dotProduct b₀ x.val
  have qv (w : Vec E 2) : φ (quad q w) = quad Q (extendVec φ w) := by
    change φ (w ⬝ᵥ q *ᵥ w) = _
    rw [φ.map_dotProduct,show φ ∘ (q *ᵥ w) = q.map φ *ᵥ (φ ∘ w) from funext (φ.map_mulVec q w)]; rfl
  let G := MvPolynomial.map (algebraMap K E) F
  have nat : MvPolynomial.map φ G = geometric F := by
    rw [show G = _ from rfl,MvPolynomial.map_map,show φ.comp (algebraMap K E) = algebraMap K (Alg K) from RingHom.ext E.val.commutes]
    rfl
  have rH : finrank E (planeFieldPoints E H) = finrank (Alg K) H :=
    (planeFieldExtension_finrank (L := Alg K) (planeFieldPoints E H)).symm.trans (congrArg (fun W : Submodule (Alg K) (Vec (Alg K) n) ↦ finrank (Alg K) W) he)
  refine ⟨fun _ h ↦ ds h,fun _ h ↦ sh h,rH ▸ dim,f₀,u₀,q,sur₀,?_,?_,?_,ker₀,?_,?_⟩
  · intro zero
    exact nz ((uv z₀).symm.trans ((congrArg φ (DFunLike.congr_fun zero z₀)).trans φ.map_zero))
  · exact Matrix.IsSymm.ext fun i j ↦ Subtype.ext (sym.apply i j)
  · intro zero
    exact nQ ((φ.map_det q).symm.trans ((congrArg φ zero).trans φ.map_zero))
  · intro x
    change u₀ x = 0 ↔ extendVec φ x.val ∈ D
    rw [← ku ⟨extendVec φ x.val,x.property⟩,← uv]
    exact (map_eq_zero_iff φ φ.injective).symm
  · intro v x
    apply φ.injective
    rw [map_mul,uv,qv,ev₀,show φ (eval x.val (polar G v.val)) = _ from evalPolar_extension φ G x.val v.val,nat]
    exact pol ⟨extendVec φ v.val,v.property⟩ ⟨extendVec φ x.val,x.property⟩

/-- The binary determinant inequality directly on the given geometric
flag over the algebraic closure of K. -/
theorem geometricBinaryOutput_overClosure (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (D S H : Submodule (Alg K) (Vec (Alg K) n)),
      F.IsHomogeneous 3 → oneBinaryOutput (geometric F) D S H →
      geometricPlaneHeight K D ≤ C*coeffHeight F*geometricPlaneHeight K H := by
  obtain ⟨C,pos,bound⟩ := geometricBinaryOutputHeight K n
  refine ⟨C,pos,?_⟩
  intro F D S H hom f
  obtain ⟨E,fd,_,de,_,he,flag⟩ := binaryOutput_finiteModel F D S H f
  let _ : FiniteDimensional K E := fd
  let _ : NumberField E := NumberField.of_module_finite K E
  rw [geometricPlaneHeight_eq D E de,geometricPlaneHeight_eq H E he]
  exact bound E F _ _ _ hom flag

end DimensionGrowth
