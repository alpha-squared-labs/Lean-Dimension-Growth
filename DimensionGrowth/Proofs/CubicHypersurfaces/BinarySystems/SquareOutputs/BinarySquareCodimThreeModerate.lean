/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareSlopeSectionCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareModerateHeightCount
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareJointHeightBox
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldPlaneFibres
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagNormal
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes

/-! In the single-line count with surface image the entire original rank-three square translation family
has the sharp number-field bound whenever the cube of its Plücker height
is within the height limit. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates.SquareFrame

private theorem originalHyperplaneCount (K : Type) [Field K] [NumberField K] (m : ℕ) : ∃ C>(0:ℝ),
    ∀ (F : Poly K (m+5)) (U : Submodule K (Vec K (m+5))),geoForm 3 F → finrank K U=m+4 → ∀ B≥(1:ℝ),
      CardBound (atHeight (hypersurface F ∩ linearPoints U) B) (C*B^(m+3)) := by
  obtain ⟨c,pc,count⟩ := properCubicSection_height_count K (m+2) 1
  refine ⟨c,pc,?_⟩
  intro F U g rank B unit
  obtain ⟨a,na,ker,_⟩ := hyperplane_normal_height U (by omega)
  let P := linForm a
  have hp : P.IsHomogeneous 1 := IsHomogeneous.sum _ _ 1 (fun i _ ↦ isHomogeneous_C_mul_X (a i) i)
  have np : P≠0 := by
    intro z
    apply na
    funext j
    have zero := congrArg (eval (Pi.single j (1:K))) z
    simpa [P,linForm,Pi.single_apply] using zero
  have ne : geometric P≠0 := (map_ne_zero_iff _ (map_injective _ (algebraMap K (Alg K)).injective)).mpr np
  have hg : (geometric F).IsHomogeneous 3 := g.1.map _
  have hQ : (geometric P).IsHomogeneous 1 := hp.map _
  have proper : ¬geometric F∣geometric P := by
    intro dv
    have deg := totalDegree_le_of_dvd_of_isDomain dv ne
    rw [hQ.totalDegree ne,hg.totalDegree g.2.ne_zero] at deg
    omega
  apply (count _ _ 1 hg g.2 hQ (by decide) (by decide) proper B unit).subset
  rintro p ⟨⟨on,inU⟩,hB⟩
  have eq : eval p.rep P=0 := by
    have ku : p.rep∈(dotProductEquiv K _ a).ker := ker ▸ inU
    simpa [P,linForm,dotProduct] using (show a ⬝ᵥ p.rep=0 from ku)
  refine ⟨⟨?_,?_⟩,hB⟩
  · exact (MvPolynomial.map_eval _ p.rep F).symm.trans ((show eval p.rep F=0 from on) ▸ map_zero _)
  · exact (MvPolynomial.map_eval _ p.rep P).symm.trans (eq ▸ map_zero _)

/-- All original projective points in the range H(U)^3≤B for a geometrically
integral cubic of singular codimension three. The centre may lie on the cubic. -/
theorem codimThree_moderateHeight (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ C>(0:ℝ),∀ {F : Poly K (m+5)} {U : Submodule K (Vec K (m+5))} (_M : SquareFrame F U),
      finrank K U=3 → geoForm 3 F → singularCodim F 3 → ∀ B≥(2:ℝ),planeHeight U^3≤B →
      CardBound (atHeight (hypersurface F) B) (C*B^(m+3)) := by
  classical
  obtain ⟨a,pa,box⟩ := nonexceptionalSlopes_box K m
  obtain ⟨c,_,balance⟩ := balancedRepresentative K
  obtain ⟨g,pg,centres⟩ := attainedJointSlopes_projective K (m+1) 1 (by norm_num)
  obtain ⟨e,pe,count⟩ := exceptionalSlopes_count K (m+4)
  obtain ⟨b,pb,sections⟩ := nontangentSlope_count K m
  obtain ⟨t,pt,tangentCount⟩ := originalHyperplaneCount K m
  let d := max 1 c
  have done : 1≤d := le_max_left ..
  have pd := zero_lt_one.trans_le done
  refine ⟨((g+a*d^(m+3))+e*b)+t,by positivity,?_⟩
  intro F U M three geo cod B two pow
  have hom := geo.1
  obtain ⟨W,dimW,coverW⟩ := M.exists_tangentCover cod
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
  let I := {s∈M.exceptionalSlopes | M.sourceHyperplane s∉binaryDoubleSections F M.L.ker}
  let V (s : I) := {p∈atHeight (hypersurface F) B | ∃ a : K,a≠0 ∧ M.L p.rep=a • s.val.rep}
  let Y := {p | ∃ s : I,p∈V s}
  have per (s : I) : CardBound (V s) (b*B^((m:ℝ)+7/3)) := sections M hom three s.val s.property.2 B two
  have small := (count M three).subset (show I⊆M.exceptionalSlopes from fun _ hs ↦ hs.1)
  have except := cardBound_of_set_cover small Y V (fun _ h ↦ h) (by positivity : 0≤b*B^((m:ℝ)+7/3)) per
  have hle : planeHeight U^2≤B^(2/3:ℝ) := by
    have estimate := Real.rpow_le_rpow (pow_nonneg (Height.mulHeight_pos _).le 3) pow (by norm_num : (0:ℝ)≤2/3)
    rwa [←Real.rpow_natCast_mul (Height.mulHeight_pos _).le,show ((3:ℕ):ℝ)*(2/3)=2 by norm_num,Real.rpow_two] at estimate
  have bad : CardBound Y ((e*b)*B^(m+3)) := by
    apply except.weaken
    calc _ ≤ (e*B^(2/3:ℝ))*(b*B^((m:ℝ)+7/3)) := by gcongr
         _ = _ := by rw [show B^(m+3)=B^((m:ℝ)+3) by rw [←Real.rpow_natCast];norm_cast,show (m:ℝ)+3=2/3+((m:ℝ)+7/3) by ring,Real.rpow_add bp (2/3:ℝ) ((m:ℝ)+7/3)];ring
  have centre := centres M hom three B one
  have tangent := tangentCount F W geo (by omega) B one
  apply ((((centre.union regular).union bad).union tangent).subset ?_).weaken (le_of_eq ?_)
  · intro p hp
    by_cases zero : M.L p.rep=0
    · exact Or.inl (Or.inl (Or.inl ⟨hp,Or.inl zero⟩))
    let s := Projectivization.mk K (M.L p.rep) zero
    obtain ⟨u,eq⟩ := Projectivization.exists_smul_eq_mk_rep K (M.L p.rep) zero
    have val : M.L p.rep=(u:K)⁻¹ • s.rep := by rw [←show (u:K) • M.L p.rep=s.rep from eq,inv_smul_smul₀ u.ne_zero]
    by_cases ex : s∈M.exceptionalSlopes
    · by_cases tang : M.sourceHyperplane s∈binaryDoubleSections F M.L.ker
      · apply Or.inr;refine ⟨⟨hp.1,?_⟩,hp.2⟩
        rw [←coverW s tang]
        apply (M.sourceHyperplane_eq s p.rep).mpr
        rw [val];simp only [Pi.smul_apply,smul_eq_mul];ring
      · exact Or.inl (Or.inr ⟨⟨s,ex,tang⟩,hp,_,inv_ne_zero u.ne_zero,val⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨hp,s,ex,_,inv_ne_zero u.ne_zero,val⟩))
  · rw [mul_pow];ring

end DimensionGrowth.BinaryOutputCoordinates.SquareFrame
