/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricSharedRootGroundPencil
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSectionVertexResidue
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootTensorVertex
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayCompatibleScales
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightPairCentre
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilZeroCentreStationary
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeQuadraticEvaluation

/-! The rank-two normal member of a conjugate shared-root pencil has a
nonzero linear frequency on its radical. Otherwise the intersection of the
two conjugate spans would lie in the kernel of both tensor outputs. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
open Pencil MovingEightPair

theorem quadricSharedRoot_markedTwist {k : Type} [Field k] [IsGalois k (Alg k)]
    [NeZero (2:k)] [NeZero (3:k)] {m n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3)
    {H : Submodule k (Vec k n)} {S E T : Submodule (Alg k) (Vec (Alg k) n)}
    (width : finrank (Alg k) S+3=n) (tensor : sharedRootTensorFlag (geometric F) E S T (baseSpace H))
    (ambient : m+2=n) (L : Vec k m →ₗ[k] Vec k n) (N : Vec k 2 →ₗ[k] Vec k n)
    (J : (Vec k m × Vec k 2) ≃ₗ[k] Vec k n) (P : Pencil k m)
    (inj : Function.Injective L) (frame : ∀ x t,J (x,t)=L x+N t) (mask : ∀ x t,J (x,t)∈H ↔ t 0=0)
    (model : ∀ x t,eval (J (x,t)) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (rank : P.M₁.rank=2) (inside : baseSpace (P.M₁.mulVecLin.ker.map L)≤S) :
    radicalRestriction P.M₁ (fun i ↦ eval ![0,1] (P.b i))≠0 := by
  let q : Vec k 2 := ![0,1]
  let U := P.M₁.mulVecLin.ker.map L
  intro dead
  have vanish (a : Vec k m) (ha : a∈P.M₁.mulVecLin.ker) : dot (fun i ↦ eval q (P.b i)) a=0 :=
    congrArg (fun (g : Dual k P.M₁.mulVecLin.ker) ↦ g ⟨a,ha⟩) dead
  have incl : U≤sectionVertexSpace F H := by
    rintro _ ⟨a,ha,rfl⟩
    have ja (v : Vec k m) : J (v,0)=L v := by rw [frame,map_zero,add_zero]
    have inH := (ja a) ▸ (mask a 0).mpr rfl
    have va : eval (L a) F=0 := by
      rw [←ja,model]
      have bz (i) : eval (0 : Vec k 2) (P.b i)=0 := by simpa using (P.bquad i).eval_smul (0:k) 0
      have cz : eval (0 : Vec k 2) P.C=0 := by simpa using P.cubic.eval_smul (0:k) 0
      rw [cz,show (fun i ↦ eval (0 : Vec k 2) (P.b i))=(0 : Vec k m) from funext bz]
      simp [Pencil.matrix,quad,dot]
    refine ⟨inH,?_⟩
    intro w hw
    obtain ⟨⟨x,t⟩,rfl⟩ := J.surjective w
    have t0 := (mask x t).mp hw
    have ray : t=t 1 • q := by funext i;fin_cases i <;> simp [q,t0]
    let b : Vec k m := fun i ↦ eval q (P.b i)
    have mat : P.matrix t=t 1 • P.M₁ := by simp [Pencil.matrix,t0]
    have coeff : (fun i ↦ eval t (P.b i))=t 1^2 • b := funext fun i ↦
      (congrArg (fun u ↦ eval u (P.b i)) ray).trans ((P.bquad i).eval_smul (t 1) q)
    have kill : (P.matrix t)*ᵥa=0 := by rw [mat,smul_mulVec,show P.M₁*ᵥa=0 from ha,smul_zero]
    have z := vanish a ha
    change b ⬝ᵥ a=0 at z
    have stable (c : k) : eval (J (x,t)+c • L a) F=eval (J (x,t)) F := by
      have sum : J (x,t)+c • L a=J (x+c • a,t) := by rw [frame,frame,map_add,map_smul];abel
      have lin : dot (fun i ↦ eval t (P.b i)) (x+c • a)=dot (fun i ↦ eval t (P.b i)) x := by
        change (fun i ↦ eval t (P.b i)) ⬝ᵥ (x+c • a)=(fun i ↦ eval t (P.b i)) ⬝ᵥ x
        simp only [coeff,dotProduct_add,dotProduct_smul,smul_dotProduct,z,smul_zero,add_zero]
      rw [sum,model,model,lin,quad_translate (P.matrix t) ((P.sym₀.smul _).add (P.sym₁.smul _)),kill]
      simp [quad,kill,dot]
    have plus : eval (J (x,t)+L a) F=eval (J (x,t)) F := by simpa using stable 1
    have minus : eval (J (x,t)-L a) F=eval (J (x,t)) F := by simpa [sub_eq_add_neg] using stable (-1)
    have deriv := cubic_direction_difference hom (J (x,t)) (L a)
    rw [plus,minus,sub_self,va,zero_add,eq_comm,mul_eq_zero,or_iff_right (NeZero.ne (2:k))] at deriv
    exact (eval_polar_eq_dot_gradient F (L a) (J (x,t))).trans deriv
  have extU : baseSpace U ≤ sectionVertexSpace (geometric F) (baseSpace H) := by
    rw [←sectionVertex_baseChange_of_odd F hom H]
    exact Submodule.span_mono (Set.image_mono incl)
  have sub := (le_inf inside extU).trans (sharedRootTensor_vertexOnSpan (hom.map _) tensor)
  have sizes := Submodule.finrank_mono sub
  rw [baseSpace_finrank] at sizes
  have dimU := (Submodule.equivMapOfInjective L inj P.M₁.mulVecLin.ker).finrank_eq
  change finrank k P.M₁.mulVecLin.ker=finrank k U at dimU
  have dims := P.M₁.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,rank,finrank_fin_fun] at dims
  have de := sharedRootTensor_kernelRank tensor
  change finrank k U≤finrank (Alg k) E at sizes
  omega

end DimensionGrowth
