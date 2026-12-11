/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryTangentFrame
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TransverseQuadricIrreducibility
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! A single bounded quadratic grid in the rational tangent space recovers
the exact distinguished scalar normal in the original `Claim.largeTernaryBlock` coordinates. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [CharZero k] {n m : ℕ}

/-- On the given tangent space the original gradient is the transverse
quadric times the row of the distinguished normal coordinate. -/
theorem largeTernary_originalTangentGradient {F : Poly k n} (hom : F.IsHomogeneous 3)
    (L : Vec k n →ₗ[k] Vec k (m+3)) (onto : Function.Surjective L)
    (M : Mat k m) (sym : M.IsSymm) (B : Fin m → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (form : ∀ x,eval x F=quadricZeroCentreModel M B (fun s ↦ eval s c) (front (n:=3) (L x)) (back (m:=m) (L x)))
    (z : Vec k n) (tang : back (m:=m) (L z)=0) :
    gradientAt F z=quad M (front (n:=3) (L z)) • L.toMatrix'.row ((0:Fin 3).natAdd m) := by
  let G := LargeTernaryCoordinates.equation M B c
  have value := LargeTernaryCoordinates.equation_eval M B c
  have old : F=linearPullback L G := by
    apply MvPolynomial.funext
    intro x
    rw [eval_linearPullback,form,←value,show Fin.append (front (n:=3) (L x)) (back (m:=m) (L x))=L x from Fin.append_castAdd_natAdd]
  obtain ⟨J,id⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have retract : linearPullback J F=G := by
    apply MvPolynomial.funext
    intro x
    rw [eval_linearPullback,old,eval_linearPullback,show L (J x)=x from DFunLike.congr_fun id x]
  have gh : G.IsHomogeneous 3 := retract ▸ homogeneous_linearPullback J hom
  let x := front (n:=3) (L z)
  have point : L z=Fin.append x 0 := by rw [←tang];exact Fin.append_castAdd_natAdd.symm
  have bv : quadricZeroCentreOutputs B 0=0 := by ext i;simpa [quadricZeroCentreOutputs] using (bh i).eval_smul (0:k) 0
  have free (j : Fin m) : gradientAt G (L z) (j.castAdd 3)=0 := by
    rw [point]
    change eval (Fin.append x 0) (pderiv _ G)=0
    rw [largeTernary_tangentialDerivative gh M sym B bh c ch value,quadricZeroCentreShift,bv]
    simp
  have tail (j : Fin 3) : gradientAt G (L z) (j.natAdd m)=if j=0 then quad M x else 0 := by
    rw [point]
    change eval (Fin.append x 0) (pderiv _ G)=_
    rw [largeTernary_normalDerivative M B c value]
    have bz (i) : eval 0 (pderiv j (B i))=0 := by
      simpa using (show (pderiv j (B i)).IsHomogeneous 1 from (bh i).pderiv).eval_smul (0:k) 0
    have cz : eval 0 (pderiv j c)=0 := by simpa using (show (pderiv j c).IsHomogeneous 2 from ch.pderiv).eval_smul (0:k) 0
    simp only [jacobian,Matrix.col,Matrix.transpose_apply,Matrix.of_apply,dotProduct,bz,zero_mul,Finset.sum_const_zero,cz,add_zero]
  funext i
  rw [old,gradientAt_linearPullback,Fin.sum_univ_add]
  simp [free,tail,ite_mul,x]

/-- In any basis of the full tangent kernel, one of its integral
{0,1,2}-grid points has gradient a nonzero multiple of the exact normal. -/
theorem largeTernary_normalGridPoint (hm : 3≤m) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (L : Vec k n →ₗ[k] Vec k (m+3)) (onto : Function.Surjective L)
    (M : Mat k m) (sym : M.IsSymm) (det : M.det≠0) (B : Fin m → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (form : ∀ x,eval x F=quadricZeroCentreModel M B (fun s ↦ eval s c) (front (n:=3) (L x)) (back (m:=m) (L x))) :
    let N := (LinearMap.funLeft k k (Fin.natAdd m : Fin 3 → Fin (m+3))).comp L
    ∀ {r : ℕ} (b : Basis (Fin r) k N.ker),∃ (u : Fin r → Fin 3) (a : k),a≠0 ∧
      gradientAt F (frameEmbedding b (quadraticGridPoint u))=a • L.toMatrix'.row ((0:Fin 3).natAdd m) := by
  intro N r b
  let P := (LinearMap.funLeft k k (Fin.castAdd 3 : Fin m → Fin (m+3))).comp (L.comp (frameEmbedding b))
  have sur : Function.Surjective P := by
    intro x
    obtain ⟨z,hz⟩ := onto (Fin.append x (0:Vec k 3))
    have tang : z∈N.ker := by change back (m:=m) (L z)=0;rw [hz];exact funext (Fin.append_right _ _)
    let v : N.ker := ⟨z,tang⟩
    refine ⟨b.equivFun v,?_⟩
    have met : frameEmbedding b (b.equivFun v)=z := congrArg Subtype.val (b.equivFun.symm_apply_apply v)
    change front (n:=3) (L (frameEmbedding b (b.equivFun v)))=x
    rw [met,hz]
    exact funext (Fin.append_left _ _)
  let q := flagFrameQuadric M
  have nz : q≠0 := (quadric_irreducible_of_effective (flagFrameQuadric_homogeneous M) (by
    rw [flagFrameQuadric_effective _ sym,rank_of_det_ne_zero det,Fintype.card_fin];exact hm)).ne_zero
  have live : linearPullback P q≠0 := by
    intro vanish
    apply nz
    apply MvPolynomial.funext
    intro x
    obtain ⟨v,rfl⟩ := sur x
    rw [←eval_linearPullback,vanish,map_zero,map_zero]
  obtain ⟨u,val⟩ := boundedQuadraticValue _ live (homogeneous_linearPullback P (flagFrameQuadric_homogeneous M)).totalDegree_le
  let x := frameEmbedding b (quadraticGridPoint u)
  have nzq : quad M (front (n:=3) (L x))≠0 := by
    rwa [eval_linearPullback,flagFrameQuadric_eval] at val
  exact ⟨u,_,nzq,largeTernary_originalTangentGradient hom L onto M sym B bh c ch form x (b.equivFun.symm (quadraticGridPoint u)).property⟩

end DimensionGrowth
