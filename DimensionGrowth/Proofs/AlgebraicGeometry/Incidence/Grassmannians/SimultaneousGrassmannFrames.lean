/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SpanningSecantSections
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.MvPolynomial.Funext

/-! A single ambient change of coordinates places every member of a
finite list of planes in a prescribed nonempty Grassmann open. This
allows the finite projection centre to be selected after the change. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [Infinite k] {c n s : ℕ}

omit [Infinite k] in
private theorem span_frameColumns (L : Vec k (c+1) →ₗ[k] Vec k n) :
    Submodule.span k (Set.range fun j ↦ L (Pi.basisFun k (Fin (c+1)) j))=L.range := by
  change Submodule.span k (Set.range (L ∘ (Pi.basisFun k (Fin (c+1)))))=_
  rw [Set.range_comp,←Submodule.map_span,(Pi.basisFun k _).span_eq,Submodule.map_top]

/-- The input planes are specified before the ambient automorphism.
Each output is a point of the original chart satisfying the original
polynomial test. -/
theorem finiteFrames_moveIntoOpen {ι : Type} [Finite ι]
    (e : Fin (c+1) ⊕ Fin s ≃ Fin n) (A : Poly k ((c+1)*s)) (nz : A≠0)
    (V : ι → Vec k (c+1) →ₗ[k] Vec k n) (injective : ∀ i, Function.Injective (V i)) :
    ∃ E : Vec k n ≃ₗ[k] Vec k n, ∀ i, ∃ W, eval W A≠0 ∧
      (chartSectionMap e W).range=((V i).range).map E.toLinearMap := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨W₀,hit⟩ : ∃ W, eval W A≠0 := by
    by_contra! h
    exact nz (MvPolynomial.funext fun x ↦ (h x).trans (map_zero _).symm)
  let L := chartSectionMap e W₀
  obtain ⟨F,test⟩ := grassmannFrame_openTest e A
  let b := Pi.basisFun k (Fin (c+1))
  let M : Mat (MvPolynomial (Fin n × Fin n) k) n := Matrix.of fun a j ↦ X (a,j)
  let matrix (z : Fin n × Fin n → k) : Mat k n := Matrix.of fun i j ↦ z (i,j)
  let vars (i : ι) (t : Fin (c+1) × Fin n) : MvPolynomial (Fin n × Fin n) k :=
    ∑ j, M t.2 j * C (V i (b t.1) j)
  let G (i : ι) := aeval (vars i) F
  have value (z : Fin n × Fin n → k) (i : ι) : eval z (G i) =
      eval (secantFrameEntries fun a ↦ (matrix z)*ᵥ(V i (b a))) F := by
    change aeval (R:=k) z (aeval _ F)=_
    rw [comp_aeval_apply,aeval_eq_eval]
    apply congrArg (fun v ↦ eval v F)
    funext t
    simp [vars,M,matrix,secantFrameEntries,Matrix.mulVec,dotProduct]
  have matrix_det (z) : eval z M.det=(matrix z).det := by
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    simp [M,matrix,Matrix.map_apply]
  have nonD : M.det≠0 := by
    let a (t : Fin n × Fin n) := (1 : Mat k n) t.1 t.2
    have ma : matrix a=1 := rfl
    intro h
    exact one_ne_zero (by rw [←Matrix.det_one (n:=Fin n) (R:=k),←ma,←matrix_det,h,map_zero])
  have nonG (i : ι) : G i≠0 := by
    let a := LinearEquiv.ofInjective (V i) (injective i)
    let l := LinearEquiv.ofInjective L (chartSectionMap_injective e W₀)
    obtain ⟨E,agrees⟩ := Submodule.exists_linearEquiv_restrict_eq (a.symm.trans l)
    let z (t : Fin n × Fin n) := E.toLinearMap.toMatrix' t.1 t.2
    have map (u : Vec k (c+1)) : (matrix z)*ᵥ(V i u)=L u := by
      rw [show matrix z=E.toLinearMap.toMatrix' from rfl,E.toLinearMap.toMatrix'_mulVec]
      have eq := agrees (a u)
      change E (V i u)=L u
      simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at eq
      simpa only [a,l,LinearEquiv.ofInjective_apply] using eq.symm
    have keep := (test (fun a ↦ L (b a))).mpr ⟨W₀,hit,span_frameColumns L⟩
    intro h
    apply keep
    have eq := value z i
    simpa only [h,map_zero,map] using eq.symm
  obtain ⟨z,hz⟩ : ∃ z, eval z (M.det*∏ i, G i)≠0 := by
    by_contra! all
    exact (mul_ne_zero nonD (Finset.prod_ne_zero_iff.mpr fun i _ ↦ nonG i))
      (MvPolynomial.funext fun x ↦ (all x).trans (map_zero _).symm)
  rw [map_mul,mul_ne_zero_iff,matrix_det,map_prod,Finset.prod_ne_zero_iff] at hz
  let E := (matrix z).toLinearEquiv' ((matrix z).invertibleOfIsUnitDet hz.1.isUnit)
  refine ⟨E,fun i ↦ ?_⟩
  have active := value z i ▸ hz.2 i (Finset.mem_univ _)
  obtain ⟨W,hW,span⟩ := (test _).mp active
  refine ⟨W,hW,span.symm.trans ?_⟩
  change Submodule.span k (Set.range fun a ↦ (E.toLinearMap.comp (V i)) (b a))=_
  rw [span_frameColumns,LinearMap.range_comp]

end DimensionGrowth
