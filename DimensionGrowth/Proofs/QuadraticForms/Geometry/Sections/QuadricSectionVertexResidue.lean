/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricResidueFlagDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.GeometricBinaryOutputModel
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankFourHessianCentres
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces

/-! The original section vertex commutes with extension to the algebraic
closure over a perfect field of odd characteristic. A nonsingular binary
output gives its dimension inside the prescribed geometric flag. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- A section vertex annihilates a nonzero binary output in both
normal directions, hence belongs to S. Inside S the same condition
is precisely the kernel of the output functional. -/
theorem oneBinaryOutput_sectionVertex_of_odd {k : Type} [Field k] [Infinite k] [NeZero (2:k)] {n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) {E S H : Submodule k (Vec k n)}
    (output : oneBinaryOutput F E S H) :
    sectionVertexSpace F H=E ∧ finrank k E+1=finrank k S := by
  obtain ⟨eS,sH,_,L,φ,N,onto,active,sym,det,kerL,kerφ,values⟩ := output
  obtain ⟨s,ns⟩ : ∃ s : S, φ s≠0 := by
    by_contra! van
    exact active (LinearMap.ext van)
  have detect (v : Vec k 2) (nv : v≠0) : ∃ w : H, L w ⬝ᵥ N*ᵥ v≠0 := by
    have row : N*ᵥ v≠0 := fun zero ↦ nv (Matrix.mulVec_injective_of_det_ne_zero det (zero.trans (N.mulVec_zero).symm))
    obtain ⟨j,nj⟩ : ∃ j, (N*ᵥ v) j≠0 := by contrapose! row; exact funext row
    obtain ⟨w,eq⟩ := onto (Pi.single j 1)
    exact ⟨w,by simpa only [eq,single_dotProduct,one_mul] using nj⟩
  have ker : φ.ker.map S.subtype=E := by
    ext x
    exact ⟨fun ⟨m,hm,e⟩ ↦ e ▸ (kerφ m).mp hm,fun mem ↦ ⟨⟨x,eS mem⟩,(kerφ _).mpr mem,rfl⟩⟩
  refine ⟨le_antisymm ?_ ?_,?_⟩
  · intro v hv
    let z : H := ⟨v,hv.1⟩
    have vanish (w x : H) : w.val ⬝ᵥ hessian F x.val *ᵥ v=0 := (hessian_doublePolar F w.val v x.val).trans
      (polar_vanishes_on_subspace (F:=polar F v) (U:=H) hv.2 w.property x.val x.property)
    have inside : v ∈ S := by
      apply (kerL z).mp
      by_contra nz
      obtain ⟨w,nonzero⟩ := detect _ nz
      have pair := binaryOutput_polarPair hom L φ N sym values s w z
      exact (mul_ne_zero (mul_ne_zero (NeZero.ne (2:k)) ns) nonzero) (pair.symm.trans (vanish w ⟨s.val,sH s.property⟩))
    let u : S := ⟨v,inside⟩
    apply (kerφ u).mp
    by_contra nz
    let e : Vec k 2 := Pi.single 0 1
    have ne : e≠0 := by intro zero; simpa [e] using congrFun zero 0
    obtain ⟨y,yv⟩ := onto e
    obtain ⟨w,nonzero⟩ := detect (L y) (yv ▸ ne)
    have pair := binaryOutput_polarPair hom L φ N sym values u w y
    have cross : w.val ⬝ᵥ hessian F u.val *ᵥ y.val=0 := by
      rw [cubicHessian_mul_swap hom]
      exact vanish w y
    exact (mul_ne_zero (mul_ne_zero (NeZero.ne (2:k)) nz) nonzero) (pair.symm.trans cross)
  · intro s hs
    let v : S := ⟨s,eS hs⟩
    refine ⟨sH (eS hs),fun x hx ↦ (values v ⟨x,hx⟩).trans ?_⟩
    rw [(kerφ v).mpr hs,zero_mul]
  · rw [← ker,Submodule.finrank_map_subtype_eq]
    exact Module.Dual.finrank_ker_add_one_of_ne_zero active

theorem sectionVertex_baseChange_of_odd {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:k)]
    {n : ℕ} (F : Poly k n) (hom : F.IsHomogeneous 3) (H : Submodule k (Vec k n)) :
    baseSpace (sectionVertexSpace F H)=sectionVertexSpace (geometric F) (baseSpace H) := by
  let η := algebraMap k (Alg k)
  let E := sectionVertexSpace (geometric F) (baseSpace H)
  have extended {P : Submodule k (Vec k n)} {x : Vec k n} (hx : x∈P) : extendVec η x∈baseSpace P :=
    Submodule.subset_span ⟨x,hx,rfl⟩
  have ground : sectionVertexSpace F H≤H := fun _ hx ↦ hx.1
  have into : baseSpace (sectionVertexSpace F H)≤E := by
    have inc : baseSpace (sectionVertexSpace F H)≤baseSpace H := Submodule.span_mono (Set.image_mono ground)
    intro d hd
    refine ⟨inc hd,?_⟩
    intro x hx
    by_contra bad
    obtain ⟨v,hv,z,hz,nonzero⟩ := normalFlag_positive_ground hom ground ⟨d,hd,x,hx,bad⟩
    exact nonzero (hv.2 z hz)
  have descent : baseSpace (planeFieldPoints k E)=E := by
    apply baseSpace_of_galoisStable
    intro σ
    have fixH := geometricPlaneAction_baseSpace σ H
    have fixF : MvPolynomial.map σ.toRingHom (geometric F)=geometric F := by
      rw [geometric,MvPolynomial.map_map]
      exact congrArg (fun φ : k →+* Alg k ↦ MvPolynomial.map φ F) (RingHom.ext σ.commutes)
    apply congrArg SetLike.coe (Submodule.eq_of_le_of_finrank_eq ?_ (geometricPlaneAction_finrank σ E))
    rintro _ ⟨d,hd,rfl⟩
    refine ⟨fixH ▸ (show extendVec σ.toRingHom d∈geometricPlaneAction n σ (baseSpace H) from ⟨d,hd.1,rfl⟩),?_⟩
    intro x hx
    obtain ⟨z,hz,rfl⟩ : x∈geometricPlaneAction n σ (baseSpace H) := fixH.symm ▸ hx
    have eq := evalPolar_extension σ.toRingHom (geometric F) z d
    rw [fixF,hd.2 z hz,map_zero] at eq
    exact eq.symm
  refine le_antisymm into ?_
  change E ≤ _
  rw [←descent]
  apply Submodule.span_mono (Set.image_mono ?_)
  intro d hd
  have dh : d∈planeFieldPoints k (baseSpace H) := hd.1
  refine ⟨(show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H) ▸ dh,?_⟩
  intro x hx
  exact η.injective ((evalPolar_extension η F x d).trans ((hd.2 _ (extended hx)).trans η.map_zero.symm))

end DimensionGrowth
