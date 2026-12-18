/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ConicPlaneHeight
public import DimensionGrowth.Sharp.ConicPlaneBad
import Mathlib.Tactic

/-! Retain the equation in the curve ideal and the nonvanishing on
the whole plane from the projection in ConicModel. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.SharpConic

theorem badModel (K : Type) [Field K] [NumberField K] :
    ∃ A ≥ (1:ℝ), ∀ (F : Poly K 4), geoForm 4 F → ∀ I : Ideal (Poly K 4),
      IsProjectiveIdeal I → DimDegree I 1 2 → F ∈ I →
      finrank K (Submodule.span K (Projectivization.rep '' idealPoints I)) = 3 →
      ∃ (y : Vec K 4) (Ψ : Poly K 6), y ≠ 0 ∧ linForm y ∈ I ∧ SharpPencil.bad F 4 (plane y) ∧
      smoothConic (K:=K) (zeroLocus (Alg K) I) ∧ chowConic (zeroLocus (Alg K) I) Ψ ∧
      planeHeight (plane y)^4 ≤ A * coeffHeight Ψ^3 := by
  obtain ⟨A,ha,upper⟩ := bound K
  refine ⟨A,ha,?_⟩
  intro F geo I prime degree contains rank
  let E := Alg K
  let ι := algebraMap K E
  let S := zeroLocus E I
  have geom := degreeTwoCurve_geometricallyPrime I prime degree rank.ge
  obtain ⟨h,chooseMap⟩ := finiteProjection 3 2 (by decide)
  obtain ⟨_,_,chooseEq⟩ := chooseMap K
  obtain ⟨A,G,_,g,geometry,_⟩ := chooseEq I 1 prime geom degree
  obtain ⟨y,ny,hy⟩ := degreeTwoCurve_planeEquation I prime degree rank
  let L := (A.map (Int.castRingHom K)).mulVecLin
  let M := (A.map (Int.castRingHom E)).mulVecLin
  let Q := linearPullback L G
  have base : geometric Q = linearPullback M (geometric G) := by
    change MvPolynomial.map ι (linearPullback L G) = _
    rw [linearPullback_baseChange]
    have mat : L.toMatrix'.map ι = A.map (Int.castRingHom E) := by ext i j; simp [L]
    rw [mat]
    rfl
  have yne : ι ∘ y ≠ 0 := fun eq ↦ ny (funext fun i ↦ ι.injective ((congrFun eq i).trans ι.map_zero.symm))
  have through (z) (hz : z ∈ S) : dot (ι ∘ y) z = 0 := by
    have ev : aeval z (linForm y) = 0 := hz _ hy
    simpa [linForm,dot,ι,E] using ev
  have image : M '' S = {p | eval p (geometric G) = 0} := geometry.2.1
  obtain ⟨eq, proper, smooth⟩ := projectedPlaneConic_geometry S (ι ∘ y) yne M (geometric G) (g.1.map ι) g.2 through image
  rw [← base] at eq proper smooth
  have hom : Q.IsHomogeneous 2 := homogeneous_linearPullback L g.1
  obtain ⟨Ψ,val,form⟩ := withValues y Q hom ny proper
  have fail : SharpPencil.bad F 4 (plane y) := by
    apply badPlane geo.1 ny hom proper
    intro z inP onQ
    have hz : z ∈ S := eq.symm ▸ (show z ∈ {x | dot (ι ∘ y) x = 0 ∧ eval x (geometric Q) = 0} from ⟨inP,onQ⟩)
    rw [geometric,eval_map]
    exact hz _ contains
  have chow : chowConic S Ψ := by rw [eq]; exact form
  have h := hyperplane_height_le_givenNormal (plane y) y ny rfl
  refine ⟨y,Ψ,ny,hy,fail,⟨y,Q,ny,hom,eq,smooth⟩,chow,?_⟩
  refine (pow_le_pow_left₀ (Height.mulHeight_pos _).le h 4).trans (upper ny hom chow.1 val ?_)
  intro z h1 h2
  exact smooth z (eq.symm ▸ (show z ∈ {x | dot (ι ∘ y) x = 0 ∧ eval x (geometric Q) = 0} from ⟨h1,h2⟩))

end DimensionGrowth.SharpConic
