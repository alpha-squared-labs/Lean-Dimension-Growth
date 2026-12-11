/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryRadialPhase
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryZeroDisplacement

/-! The original-coordinate exceptional equations for the nonopposite
scalar piece of six ternary outputs. The aligned coefficient descends
to the residue field and both zero endpoints are retained. -/

public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

/-- On the two-dimensional endpoint stratum a nonzero original cubic
value or a nonzero displacement-frequency pairing saves a full power
of the residue cardinality. This test works also at zero transverse
displacement. -/
theorem sixTernary_highPhase [NeZero (2:k)] (F : Poly k 9) (hom : F.IsHomogeneous 3)
    (e : Vec k 9 ≃ₗ[k] (Vec k 6 × Vec k 3)) (M : NormalForms (Alg k) 3 6)
    (H : Vec k 3 → Vec k 6) (G : Vec k 3 → k)
    (out : ∀ x, extendVec (algebraMap k (Alg k)) (H x)=M.mapValue (extendVec (algebraMap k (Alg k)) x))
    (form : ∀ a x, eval (e.symm (a,x)) F=dot a (H x)+G x) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (h l : Vec k 9) (high : 2≤affineDim (fullEndpointFiber M
      (extendVec (algebraMap k (Alg k)) (e h).2) (extendVec (algebraMap k (Alg k)) (normalCovector e l))))
    (outside : eval h F≠0 ∨ dot l h≠0) :
    ‖scalarPiece ψ F Set.univ (fun _ _ b r ↦ b*r*(b+r)≠0) h l‖≤16*residueSize k^5 := by
  let φ := algebraMap k (Alg k)
  let p := (e h).2
  let c := (e h).1
  let v := normalCovector e l
  let w := tangentCovector e l
  have eh : e.symm (c,p)=h := e.symm_apply_apply h
  have cubic : eval h F=dot c (H p)+G p := eh ▸ form c p
  have dual : dot l h=dot c v+dot w p := by
    rw [←eh,endpoint_dualFrame]
    exact congrArg (·+dot w p) (dotProduct_comm v c)
  by_cases zero : p=0
  · have hzero : H 0=0 := funext fun i ↦ φ.injective (by
      have z := out 0
      rw [show extendVec (algebraMap k (Alg k)) (0:Vec k 3)=0 by ext; simp [extendVec],M.quadraticValue_origin] at z
      exact (congrFun z i).trans φ.map_zero.symm)
    have origin : eval (0:Vec k 9) F=0 := by simpa using hom.eval_smul (0:k) (0:Vec k 9)
    have atOrigin : e.symm (0,0)=0 := e.symm.map_zero
    have gzero : G 0=0 := by
      have eq := (form 0 0).symm
      rw [atOrigin,origin,show dot 0 (H 0)=0 from zero_dotProduct _,zero_add] at eq
      exact eq
    have off : dot c v≠0 := by
      rcases outside with nonzero | nonzero
      · exact (nonzero (by simpa [zero,hzero,gzero,dot] using cubic)).elim
      · rw [dual,zero,show dot w 0=0 from dotProduct_zero _,add_zero] at nonzero
        exact nonzero
    exact sixTernary_zeroNormalPhase F e M H G out form ψ nt h l zero off
  have ne : extendVec φ p≠0 := fun eq ↦ zero (funext fun i ↦ φ.injective ((congrFun eq i).trans φ.map_zero.symm))
  have val : H p≠0 := by
    intro vanish
    apply ne
    apply (sixTernary_mapValue_zero M _).mp
    rw [←out,vanish]
    ext; simp [extendVec]
  obtain ⟨a,align⟩ := (sixTernary_fullEndpoint_high M).1 _ _ ne high
  change extendVec φ v=a • M.mapValue (extendVec φ p) at align
  rw [←out] at align
  obtain ⟨j,nj⟩ := Function.ne_iff.mp val
  change H p j≠0 at nj
  let b := v j/H p j
  have coeff : φ b=a := (map_div₀ φ _ _).trans ((div_eq_iff ((map_ne_zero φ).mpr nj)).mpr (congrFun align j))
  have hv : v=b • H p := funext fun i ↦ φ.injective (by
    change φ (v i)=φ (b*H p i)
    rw [map_mul,coeff]; exact congrFun align i)
  apply (sixTernary_radialPhase F hom e M H G out form ψ nt h l b zero hv ?_).trans
  · exact mul_le_mul_of_nonneg_right (by norm_num) (by dsimp [residueSize]; positivity)
  · rcases outside with nonzero | nonzero
    · exact Or.inl (cubic ▸ nonzero)
    · by_contra! both
      apply nonzero
      rw [dual,hv]
      change c ⬝ᵥ b • H p+dot w p=0
      rw [dotProduct_smul]
      change b*dot c (H p)+dot w p=0
      linear_combination b*both.1+both.2

end DimensionGrowth
