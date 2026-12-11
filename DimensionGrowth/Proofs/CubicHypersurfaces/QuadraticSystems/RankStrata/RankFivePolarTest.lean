/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputPolarTest
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalIntersectionFlag
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputPolarTest
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinarySectionDiscriminant
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent

/-! For transverse rank at least five every nonzero binary polar
covector on the span gives the required ternary determinant. The
argument takes place in the original coordinates with arbitrary
vertex dimension. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n R : ℕ}

/-- At transverse rank at least five a hyperplane cut of the span
loses at most two units of bilinear rank. It therefore supplies the
actual three test columns in the definition of the polar test. -/
theorem normalFlag_polarTest_of_activeCovectors {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R) (rank : 5 ≤ R)
    (active : ∀ v ∈ H, v ∉ S → ∃ w ∈ H, ∃ x ∈ S, w ⬝ᵥ hessian F x *ᵥ v ≠ 0) :
    polarTest F A S H := by
  classical
  obtain ⟨aS,_,_,y,Q,ny,sym,hyper,grad,rad,dim⟩ := flag
  have radical : A = restrictedMatrixRadical Q S := SetLike.coe_injective
    (rad.trans (Set.ext fun x ↦ (mem_restrictedMatrixRadical Q S x).symm))
  obtain ⟨j,hj⟩ : ∃ j, y j≠0 := by contrapose! ny; exact funext ny
  let z : Vec k n := Pi.single j 1
  have nz : z ⬝ᵥ y≠0 := by simpa [z] using hj
  have outside : z ∉ H := fun hz ↦ nz ((dotProduct_comm ..).trans ((Set.ext_iff.mp hyper z).mp hz))
  intro v vh voff
  obtain ⟨w,wh,x,xs,hit⟩ := active v vh voff
  let f := dotProductEquiv k (Fin n) (hessian F w *ᵥ v)
  let g := f.comp S.subtype
  let D := g.ker.map S.subtype
  have value (s : Vec k n) : f s = w ⬝ᵥ hessian F s *ᵥ v :=
    (dotProduct_comm ..).trans (cubicHessian_triple_swap hom w s v)
  have ng : g≠0 := fun eq ↦ hit ((value x).symm.trans (show g ⟨x,xs⟩=0 from DFunLike.congr_fun eq _))
  have mem (s : Vec k n) : s ∈ D ↔ s ∈ S ∧ f s=0 := by
    exact ⟨fun ⟨m,hm,e⟩ ↦ e ▸ ⟨m.property,hm⟩,fun h ↦ ⟨⟨s,h.1⟩,h.2,rfl⟩⟩
  have sub : D ≤ S := fun s hs ↦ ((mem s).mp hs).1
  have dimD : finrank k D+1=finrank k S := by
    rw [show D=g.ker.map S.subtype from rfl,Submodule.finrank_map_subtype_eq]
    exact Module.Dual.finrank_ker_add_one_of_ne_zero ng
  have loss := restrictedMatrixRadical_hyperplaneBound Q D S sub dimD
  rw [← radical] at loss
  obtain ⟨u,gram⟩ := restrictedGramTriple Q sym D (by omega)
  let t (i : Fin 3) := (u i).val
  refine ⟨w,wh,D,Set.ext (fun s ↦ (mem s).trans (by rw [value,hessian_doublePolar]; rfl)),dimD,
    z,outside,t,fun i ↦ (u i).property,?_,aS⟩
  rw [restrictedPolarJacobian]
  have identity : (Matrix.of fun i j ↦ cubicMixedPolar F z (t i) (t j)) =
      (2*(z ⬝ᵥ y)) • (Matrix.of fun i j ↦ (u i).val ⬝ᵥ Q *ᵥ (u j).val) := by
    ext i j
    dsimp only [Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
    rw [cubicMixedPolar_matrix]
    change t i ⬝ᵥ cubicHessianMap F z *ᵥ t j=_
    rw [cubicHessianMap_apply hom,cubicHessian_triple_swap hom,
      normalGradient_hessianPair hom sym grad (sub (u i).property) (sub (u j).property),dotProduct_smul,smul_eq_mul]
    ring
  rw [identity,Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) nz)) gram

/-- A nonsingular binary output detects every nonzero normal in H/S.
At rank five this suffices regardless of its restriction to the
radical or of the dimension of the original vertex. -/
theorem normalFlag_polarTest_of_nonsingularBinary {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A E S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R) (rank : 5 ≤ R)
    (output : oneBinaryOutput F E S H) : polarTest F A S H := by
  obtain ⟨_,_,_,L,φ,N,onto,active,sym,det,kernel,_,values⟩ := output
  obtain ⟨s,ns⟩ : ∃ s : S, φ s≠0 := by
    by_contra! van
    exact active (LinearMap.ext van)
  apply normalFlag_polarTest_of_activeCovectors hom flag rank
  intro v vh voff
  let v' : H := ⟨v,vh⟩
  have nv : L v'≠0 := fun e ↦ voff ((kernel v').mp e)
  have nrow : N*ᵥ L v'≠0 := fun e ↦ nv (Matrix.mulVec_injective_of_det_ne_zero det (e.trans (N.mulVec_zero).symm))
  obtain ⟨j,nj⟩ : ∃ j, (N*ᵥ L v') j≠0 := by contrapose! nrow; exact funext nrow
  obtain ⟨w,eq⟩ := onto (Pi.single j 1)
  refine ⟨w.val,w.property,s.val,s.property,?_⟩
  have nonzero : L w ⬝ᵥ N*ᵥ L v'≠0 := by simpa [eq] using nj
  exact (binaryOutput_polarPair hom L φ N sym values s w v') ▸ mul_ne_zero (mul_ne_zero (by norm_num) ns) nonzero

end DimensionGrowth
