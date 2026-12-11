/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourEndpoint
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.GenericallyFiniteNormalVertex
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeNormalResidueQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! The geometric four-output presentation of `Claim.exceptionalFourOutputModel` uses exactly eight
effective variables. Over a finite residue field its eight-variable
quotient is defined over that field and preserves the geometric model. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.ExceptionalFour
variable {k : Type} [Field k]

def forms (k : Type) [Field k] : Fin 4 → Poly k 4 :=
  ![X 0 ^ 2, X 1 ^ 2, X 1 * X 2, X 1 * X 3]

theorem eval_forms (t : Vec k 4) (i : Fin 4) : eval t (forms k i) = output t i := by
  fin_cases i <;> simp [forms,output]

def normal (C : Poly k 4) (hom : C.IsHomogeneous 3) : NormalForms k 4 4 where
  outputs := forms k
  quadratic i := by
    fin_cases i <;> first | exact isHomogeneous_X_pow _ _ | exact (isHomogeneous_X ..).mul (isHomogeneous_X ..)
  independent := by
    refine Fintype.linearIndependent_iff.mpr fun c rel i ↦ ?_
    have atPoint (x : Vec k 4) : ∑ j,c j*output x j=0 := by
      simpa only [smul_eq_C_mul,map_sum,map_mul,eval_C,eval_forms,map_zero] using congrArg (eval x) rel
    have first : c 0=0 := by simpa [output,Fin.sum_univ_four] using atPoint ![1,0,0,0]
    have second : c 1=0 := by simpa [output,Fin.sum_univ_four] using atPoint ![0,1,0,0]
    fin_cases i
    · exact first
    · exact second
    · simpa [output,Fin.sum_univ_four,second] using atPoint ![0,1,1,0]
    · simpa [output,Fin.sum_univ_four,second] using atPoint ![0,1,0,1]
  residual := C
  cubic := hom

theorem normal_value (C : Poly k 4) (hom : C.IsHomogeneous 3) (x : Vec k 4) :
    (normal C hom).mapValue x = output x := funext (eval_forms x)

theorem presentation_iff {n : ℕ} (F : Poly k n) :
    exceptionalFour F ↔ ∃ (C : Poly k 4) (hom : C.IsHomogeneous 3), (normal C hom).hasModel F := by
  constructor <;> rintro ⟨C,hom,L,sur,form⟩ <;> refine ⟨C,hom,L,sur,fun x ↦ ?_⟩
  · change eval x F=dot (L x).1 ((normal C hom).mapValue (L x).2)+eval (L x).2 C
    rw [normal_value]
    simpa only [output] using form x
  · have h : eval x F=dot (L x).1 ((normal C hom).mapValue (L x).2)+eval (L x).2 C := form x
    rw [normal_value] at h
    simpa only [output] using h

/-- Nonvanishing of the second output cuts out finite fibres in the
target, with an explicit point proving that this open is attained. -/
theorem genericallyFinite (C : Poly k 4) (hom : C.IsHomogeneous 3) : (normal C hom).genericallyFinite := by
  refine ⟨X 1,⟨![0,1,0,0],by simp [normal_value,output]⟩,?_⟩
  intro y good
  have nz : y 1≠0 := by simpa using good
  apply (openFibre_four y).1.subset
  intro x hx
  have eq : output x=y := (normal_value C hom x).symm.trans hx
  refine ⟨?_,eq⟩
  intro zero
  exact nz ((congrFun eq 1).symm.trans (by change x 1^2=0;simp [zero]))

theorem effective_eq [Infinite k] [NeZero (2:k)] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (model : exceptionalFour F) : effective F=8 := by
  obtain ⟨C,hC,L,sur,form⟩ := (presentation_iff F).mp model
  let E := splitEndpointCoordinates k 4 4
  let P := E.symm.toLinearMap.comp L
  have onto : Function.Surjective P := E.symm.surjective.comp sur
  obtain ⟨J,right⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have lift (y) : L (J y)=E y := E.symm.injective (by rw [E.symm_apply_apply];exact DFunLike.congr_fun right y)
  let W := linearPullback J F
  have canon (x : Vec k 8) : eval x W=dot (E x).1 ((normal C hC).mapValue (E x).2)+eval (E x).2 C :=
    (eval_linearPullback J x F).trans ((form (J x)).trans (by rw [lift]; rfl))
  have values (x) : eval x F=eval (P x) W := by rw [canon,show E (P x)=L x from E.apply_symm_apply _];exact form x
  exact (surjectiveQuotient_effective P onto values).trans ((normal C hC).genericallyFinite_effective
    ⟨E.toLinearMap,E.surjective,canon⟩ (genericallyFinite C hC) (homogeneous_linearPullback J hom))

/-- Computing the effective rank over the ground field only requires
the given presentation over its algebraic closure. -/
theorem geometric_effective [CharZero k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (model : exceptionalFour (geometric F)) : effective F=8 :=
  (effective_baseChange (E:=Alg k) F).symm.trans (effective_eq (hom.map _) model)

theorem residueQuotient [Fintype k] {n : ℕ} {F : Poly k n} (char : 3<ringChar k)
    (geo : geoForm 3 F) (model : exceptionalFour (geometric F)) :
    effective F=8 ∧ ∃ (G : Poly k 8) (L : Vec k n →ₗ[k] Vec k 8), Function.Surjective L ∧
      F=linearPullback L G ∧ geoForm 3 G ∧ exceptionalFour (geometric G) := by
  have odd : (2:k)≠0 := Ring.two_ne_zero (by omega)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr odd⟩
  obtain ⟨C,hom,present⟩ := (presentation_iff _).mp model
  obtain ⟨rank,G,L,onto,represented,geoG,M,has,eq⟩ := normalForms_residueQuotient
    (fun M ↦ M=normal C hom) (fun M _ eq has h ↦
      M.genericallyFinite_effective has (eq ▸ genericallyFinite C hom) h) char geo ⟨_,present,rfl⟩
  exact ⟨rank,G,L,onto,represented,geoG,(presentation_iff _).mpr ⟨C,hom,eq ▸ has⟩⟩

end DimensionGrowth.ExceptionalFour
