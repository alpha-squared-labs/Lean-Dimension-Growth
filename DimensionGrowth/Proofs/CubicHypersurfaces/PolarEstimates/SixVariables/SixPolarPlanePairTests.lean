/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarGeometricPlanePair
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSpecialization
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.GenericFiniteOutputSpecialization
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularLinearSpaceSpecialization
import all DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularLinearSpaceSpecialization
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantModelSpecialization
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus

/-! The geometric flag of the count for a geometric singular plane records its first singular plane
as the free plane of the same generically finite normal presentation. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel

/-- The matrix of the projection of a plane basis onto the four normal
coordinates, in the marked ten-coordinate presentation. -/
def normalRows {R : Type} (A : Matrix (Fin 10) (Fin 6) R) : Matrix (Fin 4) (Fin 6) R :=
  A.submatrix (Fin.natAdd 6) id

/-- A six-plane with normal projection of rank one. -/
def MarkedPlane {k : Type} [Field k] (F : Poly k 10) : Prop :=
  ∃ A : Matrix (Fin 10) (Fin 6) k,A.rank=6 ∧ (normalRows A).rank=1 ∧
    ∀ x,A *ᵥ x∈singularCone F

/-- The polynomial in the split normal coordinates attached to the system. -/
def coordinateForm {R : Type} [CommRing R] (Q : Fin 6 → Poly R 4) (G : Poly R 4) : Poly R 10 :=
  normalFramePolynomial (1 : Mat R 10) Q G

theorem coordinateForm_map {R E : Type} [CommRing R] [CommRing E] (φ : R →+* E)
    (Q : Fin 6 → Poly R 4) (G : Poly R 4) :
    map φ (coordinateForm Q G)=coordinateForm (fun i ↦ map φ (Q i)) (map φ G) := by
  have unit : (1 : Mat R 10).map φ=1 := by ext i j;by_cases h : i=j <;> simp [Matrix.one_apply,h]
  rw [coordinateForm,normalFramePolynomial_map,unit,coordinateForm]

/-- All restrictions of the equation and its ten first derivatives and
both rank conditions specialize at the same sixty entries of the plane. -/
theorem markedPlane_reductionTests {R : Type} [CommRing R] (F : Poly R 10) :
    ∃ H : Finset R,∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l),(∀ a∈H,φ a=0 ↔ ψ a=0) →
      MarkedPlane (map φ F) → MarkedPlane (map ψ F) := by
  let Y : Matrix (Fin 10) (Fin 6) (Poly R 60) := frameRead X
  let equations : Fin 11 → Poly R 10 := Fin.cons F (fun i ↦ pderiv i F)
  let P (i : Fin 11) := onFrame Y (map (C : R →+* Poly R 60) (equations i))
  let coeffs (i : Fin 11) := (P i).support.image (P i).coeff
  obtain ⟨H₁,full⟩ := determinantFrame_rankTests Y 6
  obtain ⟨H₂,one⟩ := determinantFrame_rankTests (normalRows Y) 1
  let S := (H₁∪H₂)∪Finset.univ.biUnion coeffs
  obtain ⟨H,transfer⟩ := polynomialFrame_specialization S
  refine ⟨H,?_⟩
  rintro k l _ _ _ _ φ ψ same ⟨A,rank,normal,sing⟩
  let u (i : Fin 60) := A ((finProdFinEquiv (m := 10) (n := 6)).symm i).1 ((finProdFinEquiv (m := 10) (n := 6)).symm i).2
  obtain ⟨v,keep⟩ := transfer k l φ ψ same u
  let α := eval₂Hom φ u
  let β := eval₂Hom ψ v
  have old : Y.map α=A := by ext i j; simp [Y,frameRead,α,u]
  have oldRows : (normalRows Y).map α=normalRows A := congrArg normalRows old
  have whole := full k l α β (fun a ha ↦ keep a (Finset.mem_union_left _ (Finset.mem_union_left _ ha)))
  have line := one k l α β (fun a ha ↦ keep a (Finset.mem_union_left _ (Finset.mem_union_right _ ha)))
  refine ⟨Y.map β,whole.mp (old ▸ rank),line.mp (oldRows ▸ normal),?_⟩
  have specialize {E : Type} [Field E] (ρ : R →+* E) (x : Vec E 60) (i : Fin 11) :
      map (eval₂Hom ρ x) (P i)=onFrame (Y.map (eval₂Hom ρ x)) (map ρ (equations i)) := by
    rw [show P i=_ from rfl,frame_map,MvPolynomial.map_map,eval₂Hom_comp_C]
  have eq (i : Fin 11) : map α (P i)=0 := by
    rw [show α=eval₂Hom φ u from rfl,specialize,show Y.map (eval₂Hom φ u)=A from old]
    apply MvPolynomial.funext
    intro x
    rw [frame_eval,map_zero]
    cases i using Fin.cases with
    | zero => exact (sing x).1
    | succ j => simpa only [equations,Fin.cons_succ,←pderiv_map] using (sing x).2 j
  have vanish (x : Vec l 6) (i : Fin 11) : eval ((Y.map β) *ᵥ x) (map ψ (equations i))=0 := by
    have new := coefficientTests (P i) α β (fun a ha ↦ keep a (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simpa only [coeffs,Finset.mem_image] using ha⟩))) (eq i)
    rw [show β=eval₂Hom ψ v from rfl,specialize] at new
    exact (frame_eval ..).symm.trans ((congrArg (eval x) new).trans (map_zero _))
  exact fun x ↦ ⟨vanish x 0,fun i ↦ by simpa only [equations,Fin.cons_succ,pderiv_map] using vanish x i.succ⟩

/-- Generic finiteness and the second singular six-plane are transferred
in the coordinates of one and the same normal presentation. -/
theorem planePair_systemTests : NormalSystemTests 4 6
    (fun _ _ M ↦ M.genericallyFinite ∧ MarkedPlane (coordinateForm M.outputs M.residual)) := by
  intro R _ Q G
  obtain ⟨A,gen⟩ := genericallyFiniteOutput_reductionTests Q
  obtain ⟨B,plane⟩ := markedPlane_reductionTests (coordinateForm Q G)
  refine ⟨A∪B,?_⟩
  rintro k l _ _ _ _ φ ψ same M N old new g h ⟨finite,wit⟩
  have u := plane k l φ ψ (fun a ha ↦ same a (Finset.mem_union_right _ ha))
  rw [coordinateForm_map,coordinateForm_map,funext old,funext new,g,h] at u
  exact ⟨gen k l φ ψ (fun a ha ↦ same a (Finset.mem_union_left _ ha)) M N
    (fun i ↦ (old i).symm) (fun i ↦ (new i).symm) finite,u wit⟩

end DimensionGrowth.SixPolarBinaryModel
