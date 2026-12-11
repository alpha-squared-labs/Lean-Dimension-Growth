/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalDenseJoint
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilSplitModelExtension
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen

/-! The physical support over the ground field maps into the same
displacement and frequency equations over the algebraic closure. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil
variable {k : Type} [Field k]

theorem denseJoint_extend (F : Poly k 9) (V : Submodule k (Vec k 7)) (A : Mat k 7) (I : Fin 6 ↪ Fin 7)
    (a b : Vec k 7) (s t : Vec k 2) (z : Vec k 18) (hz : z∈denseJoint F V A I a b s t) :
    let ι := algebraMap k (Alg k)
    geomGrid (denseJoint (geometric F) (baseSpace V) (A.map ι) I (extendVec ι a) (extendVec ι b) (extendVec ι s) (extendVec ι t)) z := by
  intro ι
  let h := front (m:=9) (n:=9) z
  let w := back (m:=9) (n:=9) z
  let v := front (m:=7) (n:=2) w
  let l := back (m:=7) (n:=2) w
  have pair {n} (u v : Vec k n) : dot (extendVec ι u) (extendVec ι v)=ι (dot u v) := by simp [dot,extendVec]
  have pol (c : Vec k 7) (q : Vec k 2) (ok : eval h (polar F (Fin.append ((-(2:k)⁻¹) • c) q))=0) :
      eval (extendVec ι h) (polar (geometric F) (Fin.append ((-(2:Alg k)⁻¹) • extendVec ι c) (extendVec ι q)))=0 := by
    have grad : gradientAt (geometric F) (extendVec ι h)=extendVec ι (gradientAt F h) := by
      funext i;change eval (extendVec ι h) (pderiv i (MvPolynomial.map ι F))=ι (eval h (pderiv i F))
      rw [pderiv_map,MvPolynomial.map_eval];rfl
    have coords : Fin.append ((-(2:Alg k)⁻¹) • extendVec ι c) (extendVec ι q)=extendVec ι (Fin.append ((-(2:k)⁻¹) • c) q) := by
      rw [mapAppend];congr 1;funext i;change -(2:Alg k)⁻¹*ι (c i)=ι (-(2:k)⁻¹*c i);rw [map_mul,map_neg,map_inv₀,map_ofNat]
    rw [eval_polar_eq_dot_gradient] at ok ⊢
    change dot _ (gradientAt (geometric F) (extendVec ι h))=0
    rw [coords,grad,pair,show dot _ (gradientAt F h)=0 from ok,map_zero]
  have freq (q : Vec k 2) (c : Vec k 7) (ok : w∈freeRayFrequencySpace V q c true) :
      extendVec ι w∈freeRayFrequencySpace (baseSpace V) (extendVec ι q) (extendVec ι c) true := by
    obtain ⟨hv,hl⟩ := (mem_freeRayFrequencySpace V q c true w).mp ok
    apply (mem_freeRayFrequencySpace _ _ _ true _).mpr
    refine ⟨Submodule.subset_span ⟨v,hv,rfl⟩,fun _ ↦ ?_⟩
    change dot (extendVec ι l) (extendVec ι q)-dot (extendVec ι c) (extendVec ι v)/2=0
    rw [pair,pair,←map_ofNat ι 2,←map_div₀,←map_sub]
    exact (map_eq_zero_iff _ ι.injective).mpr (hl rfl)
  have dual : eval (extendVec ι w) (denseFrequencyQuadric I ((A.map ι).submatrix I I))=0 := by
    let B := A.submatrix I I
    have zero := hz.2.2.2
    change eval w (denseFrequencyQuadric I B)=0 at zero
    rw [denseFrequencyQuadric_eval] at zero ⊢
    change quad (ι.mapMatrix B).adjugate (extendVec ι (v ∘ I))=0
    rw [←RingHom.map_adjugate]
    have eq : quad (ι.mapMatrix B.adjugate) (extendVec ι (v ∘ I))=ι (quad B.adjugate (v ∘ I)) := by
      simp [quad,dot,mulVec,dotProduct,extendVec,RingHom.mapMatrix_apply]
    rw [eq,zero,map_zero]
  exact ⟨pol a s hz.1,pol b t hz.2.1,⟨freq s a hz.2.2.1.1,freq t b hz.2.2.1.2⟩,dual⟩

end DimensionGrowth.MovingRadical
