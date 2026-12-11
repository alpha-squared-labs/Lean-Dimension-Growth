/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputResidualPolars

/-! The three original Plücker height inequalities for a single square
output. The alternative is detected by the residual polar on T. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem residualHeightAlternative (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (F : Poly K n) (S T H : Submodule K (Vec K n)) (u w : Vec K n →ₗ[K] K),
      F.IsHomogeneous 3 → (S : Set (Vec K n))={x | x∈H ∧ ∀ v∈H, eval x (polar F v)=0} →
      (∃ s∈S, u s≠0) → (∃ x∈H, w x≠0) → H ⊓ w.ker=T →
      finrank K H+1=n → finrank K S+2=finrank K H →
      (∀ s∈S, ∀ x∈H, eval x (polar F s)=u s*(w x)^2) →
      planeHeight S^3 ≤ C*coeffHeight F*planeHeight T^3 ∨
      planeHeight S^2 ≤ C*coeffHeight F*planeHeight H*planeHeight T := by
  obtain ⟨c,hc,inside⟩ := squarePolarFlag_height K n 2 2
  obtain ⟨b,_,outside⟩ := squarePolarFlag_height K n 1 2
  refine ⟨max c b,hc.trans (le_max_left ..),?_⟩
  intro F S T H u w hom intrinsic nu nw kerW dh width square
  obtain ⟨x,hx,wx⟩ := nw
  have nz : w.comp H.subtype≠0 := fun h ↦ wx (DFunLike.congr_fun h (⟨x,hx⟩ : H))
  have dt := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  rw [LinearMap.ker_comp,← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype,kerW] at dt
  obtain ⟨a,z,kerZ,nz,values,choice⟩ := squareOutput_residualPolars hom intrinsic u w nu kerW (by omega) dt square
  have ht : finrank K (coordinateAnnihilator T)=2 := by have := coordinateAnnihilator_rank T; omega
  have posF : 0 ≤ coeffHeight F := (Height.mulHeight_pos _).le
  have posH : 0 ≤ planeHeight H := (Height.mulHeight_pos _).le
  have posT : 0 < planeHeight T := Height.mulHeight_pos _
  rcases choice with ⟨active,kerA⟩ | ⟨active,kerA⟩
  · left
    have tH : T≤H := kerW ▸ inf_le_left
    have bound := inside F T T a z hom ht ht active nz (fun d hd ↦ values d (tH hd))
    rw [kerA,kerZ] at bound
    calc
      _ = planeHeight S*planeHeight S^2 := by ring
      _ ≤ c*coeffHeight F*planeHeight T*planeHeight T^2 := bound
      _ = c*coeffHeight F*planeHeight T^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) posF) (pow_nonneg posT.le 3)
  · right
    have hH : finrank K (coordinateAnnihilator H)=1 := by have := coordinateAnnihilator_rank H; omega
    have bound := outside F H T a z hom hH ht active nz values
    rw [kerA,kerZ] at bound
    apply (mul_le_mul_iff_right₀ posT).mp
    calc
      _ ≤ b*coeffHeight F*planeHeight H*planeHeight T^2 := bound
      _ ≤ max c b*coeffHeight F*planeHeight H*planeHeight T^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) posF) posH) (sq_nonneg _)
      _ = planeHeight T*(max c b*coeffHeight F*planeHeight H*planeHeight T) := by ring

/-- All three height estimates on the actual square-output flag. The
coefficient bound precedes the form and depends on neither its conjugate
parameters nor the field over which a square was first recognized. -/
theorem squareOutput_originalHeightAlternatives (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (F : Poly K n) (A S : Submodule (Alg K) (Vec (Alg K) n)) (H : Submodule K (Vec K n))
      (r : ℕ) (f : Vec (Alg K) n →ₗ[Alg K] Alg K) (p : Vec (Alg K) n),
      F.IsHomogeneous 3 → singularCodim F 3 → normalFlag (geometric F) A S (baseSpace H) r →
      finrank (Alg K) S+2=finrank (Alg K) (baseSpace H) → p∈baseSpace H → f p=1 →
      (∀ s∈S, ∀ x∈baseSpace H, eval x (polar (geometric F) s)=(f x)^2*eval p (polar (geometric F) s)) →
      (∃ s∈S, eval p (polar (geometric F) s)≠0) →
      let V := sectionVertexSpace F H
      let S₀ := planeFieldPoints K S
      let T₀ := planeFieldPoints K (baseSpace H ⊓ f.ker)
      planeHeight V*planeHeight T₀^2 ≤ C*coeffHeight F*planeHeight S₀*planeHeight H^2 ∧
      (planeHeight S₀^3 ≤ C*coeffHeight F*planeHeight T₀^3 ∨
        planeHeight S₀^2 ≤ C*coeffHeight F*planeHeight H*planeHeight T₀) := by
  obtain ⟨a,ha,primary⟩ := squareOutput_originalVertexHeight K n
  obtain ⟨b,_,secondary⟩ := residualHeightAlternative K n
  refine ⟨max a b,ha.trans (le_max_left ..),?_⟩
  intro F A S H r f p hom cod flag width ph fp square active V S₀ T₀
  have singular := squareOutput_reducedSingularSpan hom cod flag width f p ph fp square active
  obtain ⟨desc,_⟩ := intrinsicNormalFlag_descends hom flag singular
  have Tdesc := squareOutput_kernelPlane_descends desc f p square active
  obtain ⟨vertex,dim⟩ := squareOutput_originalVertex hom singular f p ph square active
  have ds : finrank K S₀=finrank (Alg K) S := by rw [←baseSpace_finrank,show baseSpace S₀=S from desc]
  obtain ⟨u,w,nu,nw,_,kerW,formula⟩ := squareOutput_originalFactors flag.2.1 f p ph fp square Tdesc vertex (dim.trans ds.symm)
  have dh := flag.2.2.1
  rw [baseSpace_finrank] at dh
  have widthK := width
  rw [baseSpace_finrank,←ds] at widthK
  have posF : 0 ≤ coeffHeight F := (Height.mulHeight_pos _).le
  have posS : 0 ≤ planeHeight S₀ := (Height.mulHeight_pos _).le
  have posH : 0 ≤ planeHeight H := (Height.mulHeight_pos _).le
  have posT : 0 ≤ planeHeight T₀ := (Height.mulHeight_pos _).le
  refine ⟨(primary F A S H r f p hom cod flag width ph fp square active).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) posF) posS) (sq_nonneg _)),?_⟩
  have higher := secondary F S₀ T₀ H u w hom (sectionTangentLocus_groundPoints singular) nu nw kerW dh widthK formula
  rcases higher with h | h
  · exact Or.inl (h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) posF) (pow_nonneg posT 3)))
  · exact Or.inr (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) posF) posH) posT))

end DimensionGrowth
