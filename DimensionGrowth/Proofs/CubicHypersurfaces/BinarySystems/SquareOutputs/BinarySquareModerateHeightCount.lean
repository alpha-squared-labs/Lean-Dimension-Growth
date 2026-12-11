/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareProperCentralSection
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareModerateHeightBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareJointHeightProjective
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.VariableDegreeSurfaceCut
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareJointHeightBox

/-! The entire translation range H(U)^3≤B, when the original cubic is
nonzero somewhere on its central binary kernel. Each exceptional original
slope section is a geometrically integral cubic; its saving pays for all
O(H(U)^2) such directions at once. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates.SquareFrame

private theorem cubicSectionHeight (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ C>(0:ℝ),∀ (F : Poly K (m+5)) (W : Submodule K (Vec K (m+5))),F.IsHomogeneous 3 → finrank K W=m+4 →
      (∀ b : Basis (Fin (m+4)) K W,geoForm 3 (linearPullback (frameEmbedding b) F)) →
      ∀ B≥(2:ℝ),CardBound (atHeight (hypersurface F ∩ linearPoints W) B) (C*B^((m:ℝ)+7/3)) := by
  obtain ⟨a,κ,pa,_,pub⟩ := publishedCounting_proved K (m+3) (by omega)
  obtain ⟨l,pl,logs⟩ := logPower_height_bound κ (by norm_num : (0:ℝ)<1/12)
  obtain ⟨c,pc,frames⟩ := minimumFrame_sectionTransfer K (m+5) (m+4) (by omega)
  let d := max 1 c
  have one : 1≤d := le_max_left ..
  have pd := zero_lt_one.trans_le one
  refine ⟨a*l*d^((m:ℝ)+7/3),by positivity,?_⟩
  intro F W hom rank all B two
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  let R := d*B
  have up : B≤R := le_mul_of_one_le_left bp.le one
  have large := two.trans up
  have ro := bo.trans up
  have rp := zero_lt_one.trans_le ro
  obtain ⟨b,_,carry⟩ := frames W rank
  let G := linearPullback (frameEmbedding b) F
  have cap := (pub G 3 R (all b).1 (all b).irreducible large).2 rfl
  have root : (8/5:ℝ)≤Real.sqrt 3 := by
    have r := Real.sqrt_nonneg 3
    have rs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    nlinarith
  have frac : 2/Real.sqrt 3≤5/4 := (div_le_iff₀ (Real.sqrt_pos_of_pos (by norm_num : (0:ℝ)<3))).mpr (by linarith)
  have exp : ((m+3:ℕ):ℝ)-2+2/Real.sqrt 3+1/12≤(m:ℝ)+7/3 := by push_cast;linarith
  have estimate : CardBound (atHeight (hypersurface G) R) ((a*l*d^((m:ℝ)+7/3))*B^((m:ℝ)+7/3)) := by
    apply cap.weaken
    calc _ ≤ a*R^(((m+3:ℕ):ℝ)-2+2/Real.sqrt 3)*(l*R^(1/12:ℝ)) := mul_le_mul_of_nonneg_left (logs R large) (by positivity)
         _ = a*l*R^(((m+3:ℕ):ℝ)-2+2/Real.sqrt 3+1/12) := by rw [Real.rpow_add rp _ (1/12:ℝ)];ring
         _ ≤ a*l*R^((m:ℝ)+7/3) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ro exp) (mul_nonneg pa.le pl.le)
         _ = _ := by dsimp only [R];rw [Real.mul_rpow pd.le bp.le];ring
  have width : c*B/relMinimum W 1≤R := (div_le_self (mul_nonneg pc.le bp.le)
    (relMinimum_one_le _ (by decide) (by omega))).trans (mul_le_mul_of_nonneg_right (le_max_right ..) bp.le)
  have bound := carry F 3 hom Set.univ B _ (estimate.subset (fun p hp ↦ ⟨hp.1.1,hp.2.trans width⟩))
  exact bound.subset (fun p hp ↦ ⟨⟨hp.1.1,hp.1.2,Set.mem_univ _⟩,hp.2⟩)

/-- All original projective points in the range H(U)^3≤B. The central
restriction hypothesis is tested over K and is independent of B. -/
theorem properCentre_moderateHeight (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ C>(0:ℝ),∀ {F : Poly K (m+5)} {U : Submodule K (Vec K (m+5))} (M : SquareFrame F U),
      finrank K U=3 → F.IsHomogeneous 3 → (∃ z,M.L z=0 ∧ eval z F≠0) → ∀ B≥(2:ℝ),planeHeight U^3≤B →
      CardBound (atHeight (hypersurface F) B) (C*B^(m+3)) := by
  classical
  obtain ⟨a,pa,box⟩ := nonexceptionalSlopes_box K m
  obtain ⟨c,_,balance⟩ := balancedRepresentative K
  obtain ⟨g,pg,centres⟩ := attainedJointSlopes_projective K (m+1) 1 (by norm_num)
  obtain ⟨e,pe,count⟩ := exceptionalSlopes_count K (m+4)
  obtain ⟨b,pb,sections⟩ := cubicSectionHeight K m
  let d := max 1 c
  have done : 1≤d := le_max_left ..
  have pd := zero_lt_one.trans_le done
  refine ⟨(g+a*d^(m+3))+e*b,by positivity,?_⟩
  intro F U M three hom central B two pow
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  have grow := le_mul_of_one_le_left bp.le done
  have cap := box M three (d*B) (one_le_mul_of_one_le_of_one_le done one) (pow.trans grow)
  choose r nr bounded using balance (m+5)
  let z (p : Point K (m+5)) := r p • p.rep
  have nz (p) : z p≠0 := smul_ne_zero (nr p) p.rep_ne_zero
  have back (p) : Projectivization.mk K (z p) (nz p)=p :=
    ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨r p,rfl⟩).trans p.mk_rep
  have inj : Function.Injective z := by intro p q eq;rw [←back p,←back q];congr 1
  let active := {p∈atHeight (hypersurface F) B | ∃ s∉M.exceptionalSlopes, ∃ h : K,h≠0 ∧ M.L p.rep=h • s.rep}
  have maps : Set.MapsTo z active {x∈zeroBox F (d*B) | ∃ s∉M.exceptionalSlopes, ∃ h : K,h≠0 ∧ M.L x=h • s.rep} := by
    rintro p ⟨⟨van,height⟩,s,hs,b,nb,eq⟩
    have inBox : z p∈integralBox K (m+5) (d*B) := ⟨(bounded p).1,fun i v ↦ ((bounded p).2 i v).trans
      (mul_le_mul (le_max_right ..) height p.mulHeight_pos.le pd.le)⟩
    refine ⟨⟨inBox,by rw [show z p=r p • p.rep from rfl,hom.eval_smul,show eval p.rep F=0 from van,mul_zero]⟩,
      s,hs,r p*b,mul_ne_zero (nr p) nb,?_⟩
    rw [show z p=r p • p.rep from rfl,map_smul,eq,smul_smul]
  have regular : CardBound active (a*(d*B)^(m+3)) := ⟨Set.Finite.of_injOn maps inj.injOn cap.1,
    (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn z maps inj.injOn cap.1)).trans cap.2⟩
  let V (s : M.exceptionalSlopes) := atHeight (hypersurface F ∩ linearPoints (M.sourceHyperplane s.val)) B
  let Y := {p | ∃ s : M.exceptionalSlopes,p∈V s}
  have per (s : M.exceptionalSlopes) : CardBound (V s) (b*B^((m:ℝ)+7/3)) := by
    have rank := (M.sourceHyperplane_rank_height s.val).1
    exact sections F _ hom (by omega) (M.sourceHyperplane_geoForm three hom central _) B two
  have except := cardBound_of_set_cover (count M three) Y V (fun _ h ↦ h) (by positivity : 0≤b*B^((m:ℝ)+7/3)) per
  have hle : planeHeight U^2≤B^(2/3:ℝ) := by
    have estimate := Real.rpow_le_rpow (pow_nonneg (Height.mulHeight_pos _).le 3) pow (by norm_num : (0:ℝ)≤2/3)
    rwa [←Real.rpow_natCast_mul (Height.mulHeight_pos _).le,show ((3:ℕ):ℝ)*(2/3)=2 by norm_num,Real.rpow_two] at estimate
  have bad : CardBound Y ((e*b)*B^(m+3)) := by
    apply except.weaken
    calc _ ≤ (e*B^(2/3:ℝ))*(b*B^((m:ℝ)+7/3)) := by gcongr
         _ = _ := by rw [show B^(m+3)=B^((m:ℝ)+3) by rw [←Real.rpow_natCast];norm_cast,show (m:ℝ)+3=2/3+((m:ℝ)+7/3) by ring,Real.rpow_add bp (2/3:ℝ) ((m:ℝ)+7/3)];ring
  have centre := centres M hom three B one
  apply (((centre.union regular).union bad).subset ?_).weaken (le_of_eq ?_)
  · intro p hp
    by_cases zero : M.L p.rep=0
    · exact Or.inl (Or.inl ⟨hp,Or.inl zero⟩)
    let s := Projectivization.mk K (M.L p.rep) zero
    obtain ⟨u,eq⟩ := Projectivization.exists_smul_eq_mk_rep K (M.L p.rep) zero
    have val : M.L p.rep=(u:K)⁻¹ • s.rep := by rw [←show (u:K) • M.L p.rep=s.rep from eq,inv_smul_smul₀ u.ne_zero]
    by_cases ex : s∈M.exceptionalSlopes
    · apply Or.inr;refine ⟨⟨s,ex⟩,⟨hp.1,?_⟩,hp.2⟩
      apply (M.sourceHyperplane_eq s p.rep).mpr
      rw [val];simp only [Pi.smul_apply,smul_eq_mul];ring
    · exact Or.inl (Or.inr ⟨hp,s,ex,_,inv_ne_zero u.ne_zero,val⟩)
  · rw [mul_pow];ring

end DimensionGrowth.BinaryOutputCoordinates.SquareFrame
