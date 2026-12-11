/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalEndpointDivisor
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankLocal
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.QuotientAdmissibleOpen
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient

/-! A binary homogeneous divisor with a zero on the marked axis gives
an admissible endpoint open for that specified hyperplane in the original frame. -/
public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.Pencil
variable {k : Type} [Field k] {n d : ℕ}

theorem markedBinaryPolynomialOpen (Q : Vec k n →ₗ[k] Vec k 2) (onto : Function.Surjective Q)
    (H : Submodule k (Vec k n)) (mark : ∀ x,x∈H ↔ Q x 0=0)
    (D : Poly k 2) (pos : 0<d) (hom : D.IsHomogeneous d) (nz : D≠0) (axis : eval ![0,1] D=0) :
    ∃ O : Set (Vec (Alg k) n),admissibleOpen (baseSpace H) O (n+(2+d+1)) ∧
      ∀ x : Vec k n,geomGrid O x ↔ eval (Q x) D≠0 := by
  let U := {t : Vec (Alg k) 2 | eval t (geometric D)≠0}
  let ι := algebraMap k (Alg k)
  let p := extendVec ι (![0,1] : Vec k 2)
  obtain ⟨_,cx,V,_,cap,dims,cut,stable⟩ := MovingRadical.polynomialOpen pos D hom nz
  have absent : p∉U := by
    change ¬eval (ι ∘ (![0,1] : Vec k 2)) (MvPolynomial.map ι D)≠0
    rw [←MvPolynomial.map_eval,axis,map_zero]
    simp
  change U=_ at cut
  rw [cut] at absent
  obtain ⟨W,hW,hp⟩ : ∃ W∈V,p∈W := by simpa using absent
  have same : coordinateHyperplane (Alg k) (0:Fin 2)=W := by
    apply Submodule.eq_of_le_of_finrank_le
    · intro t ht
      have t0 : t 0=0 := ht
      have eq : t=t 1 • p := by funext i;fin_cases i <;> simp [p,extendVec,t0]
      exact eq ▸ W.smul_mem _ hp
    have hd := dims W hW
    have coord := (coordinateHyperplane_admissibleOpen k (0:Fin 2)).2
    obtain ⟨planes,member,_,hyper,_⟩ := coord
    have dim := hyper _ member
    rw [coordinateHyperplane_baseSpace] at dim
    omega
  have adm : admissibleOpen (baseSpace (coordinateHyperplane k (0:Fin 2))) U (2+d+1) := by
    rw [coordinateHyperplane_baseSpace,same]
    exact ⟨cx,V,hW,cap,dims,cut,stable⟩
  have Hq : H=(coordinateHyperplane k (0:Fin 2)).comap Q := Submodule.ext fun x ↦ mark x
  rw [Hq,baseSpace_quotientComap Q onto]
  refine ⟨_,admissibleOpen_quotientPreimage Q adm (geometricQuotient_surjective Q onto),fun x ↦ ?_⟩
  change eval ((Q.toMatrix'.map ι).mulVecLin (extendVec ι x)) (MvPolynomial.map ι D)≠0 ↔ _
  rw [show (Q.toMatrix'.map ι).mulVecLin (extendVec ι x)=ι ∘ Q x from geometricQuotient_extendVec Q x,
    ←MvPolynomial.map_eval,map_ne_zero_iff _ ι.injective]

end DimensionGrowth.Pencil
