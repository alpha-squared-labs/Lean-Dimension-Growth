/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveZeroCentreSupports
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient

/-! The exceptional centre support in the original displacement-frequency
coordinates and the actual residue-field bound off that support. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The two frequency supports pull back to the original parameters in
any geometric endpoint frame. They are independent of the character. -/
theorem planeConicFive_originalZeroCentreSupports :
    ∃ c : ℕ,∀ (k : Type) [Field k] (E : Endpoint k 9 5 4) (A : Mat (Alg k) 3),
      (∀ x,(fun i ↦ eval x (E.H i))=planeConicFiveValues A x) → (∀ x∈E.normalOpen,x 0≠0) →
      ∃ V W : Set (Vec (Alg k) (9+9)),complexity V c ∧ complexity W c ∧
        codimAtLeast V 3 ∧ codimAtLeast W 4 ∧ ∀ (h l : Vec k 9) (z : Vec (Alg k) (4+2)),
        z∈(E.reduced h l true).domain 0 → z∉planeConicFiveRegularCentre E h l →
        let p := (E.frame (extendVec (algebraMap k (Alg k)) h)).2
        let v := normalCovector E.frame (extendVec (algebraMap k (Alg k)) l)
        let U := -(v 1)/(p 0)^2
        geomGrid V (Fin.append h l) ∧ (v 0+U*quad A (Fin.tail p)=0 → geomGrid W (Fin.append h l)) := by
  obtain ⟨a,support⟩ := planeConicFive_zeroCentreSupports
  refine ⟨18+a,?_⟩
  intro k _ E A out marked
  let K := Alg k
  let ι := algebraMap k K
  obtain ⟨V,W,cv,cw,dv,dw,contains⟩ := support K (E.H 0) (E.quad 0).totalDegree_le
  let cut := LinearMap.funLeft K K (Fin.castAdd 9 : Fin 9 → Fin (9+9))
  let L := cut.comp (normalPair_twistFrame E.frame).toLinearMap
  have onto := (LinearMap.funLeft_surjective_of_injective K K _ (Fin.castAdd_injective 9 9)).comp (normalPair_twistFrame E.frame).surjective
  refine ⟨L ⁻¹' V,L ⁻¹' W,complexity_linearPullback L cv,complexity_linearPullback L cw,
    codimAtLeast_surjectivePreimage L onto dv,codimAtLeast_surjectivePreimage L onto dw,?_⟩
  intro h l z mem off p v U
  obtain ⟨_,_,freq,_⟩ := planeConicFive_nonoppositeZeroCentre E A out marked h l z mem off
  have here := contains p v U freq
  have read : L (extendVec ι (Fin.append h l))=Fin.append p v := by
    let s := extendVec ι (Fin.append h l)
    have loc : front (n:=9) s=extendVec ι h := funext fun i ↦ congrArg ι (Fin.append_left ..)
    have fr : back (m:=9) s=extendVec ι l := funext fun i ↦ congrArg ι (Fin.append_right ..)
    change cut ((normalPair_twistFrame E.frame) s)=_
    rw [normalPair_twistFrame_apply,loc,fr]
    exact funext fun i ↦ Fin.append_left _ _ i
  change L (extendVec ι (Fin.append h l))∈V ∧ (_ → L (extendVec ι (Fin.append h l))∈W)
  rw [read]
  exact ⟨here.1,fun spec ↦ here.2 (by simpa only [show eval p (E.H 0)=quad A (Fin.tail p) from congrFun (out p) 0] using spec)⟩

open EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Outside a uniformly bounded original codimension-three support, the
entire nonopposite transform is controlled by the regular centre. The
same cutoff gives the smaller amplitude whenever the incidence is a curve. -/
theorem planeConicFive_nonoppositeRegularAmplitude (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι)) (b : ℕ) :
    ∃ (p₀ c : ℕ) (C : ℝ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (E : Endpoint k 9 5 4) (A : Mat (Alg k) 3),
        (∀ x,(fun i ↦ eval x (E.H i))=planeConicFiveValues A x) → E.normalOpen={x | x 0≠0} →
        complexity E.openSet b → ∃ V : Set (Vec (Alg k) (9+9)),complexity V c ∧ codimAtLeast V 3 ∧
          ∀ (h l : Vec k 9) (ψ : AddChar k ℂ),ψ≠1 → ¬geomGrid V (Fin.append h l) →
            ‖E.original ψ h l true‖ ≤ C*residueSize k^5 ∧
            (dimAtMost (planeConicFiveRegularCentre E h l) 1 → ‖E.original ψ h l true‖ ≤ C*residueSize k^4) := by
  obtain ⟨c,supports⟩ := planeConicFive_originalZeroCentreSupports
  obtain ⟨p,C,pos,arith⟩ := orth (max 9 b)
  refine ⟨max 2 p,c,C,pos,?_⟩
  intro k _ _ high E A out mask size
  have marked (x) (hx : x∈E.normalOpen) : x 0≠0 := by rwa [mask] at hx
  obtain ⟨V,_,cv,_,dv,_,contains⟩ := supports k E A out marked
  refine ⟨V,cv,dv,?_⟩
  intro h l ψ nt outside
  have equal : (E.reduced h l true).domain 0=planeConicFiveRegularCentre E h l := by
    ext z
    exact ⟨fun hz ↦ Classical.byContradiction fun neg ↦ outside (contains h l z hz neg).1,fun h ↦ h.1⟩
  have odd : ringChar k≠2 := by omega
  have cx := size.enlarge (le_max_right 9 b)
  have estimate (d : ℕ) (dim : dimAtMost (planeConicFiveRegularCentre E h l) d) :
      ‖E.original ψ h l true‖ ≤ C*residueSize k^((5:ℝ)-2+(2*d:ℕ)/2) := by
    have cap := equal.symm ▸ dim
    have zero (i : ℕ) (late : i>2*d) := E.geometricRanks_reduced_above_dimension h l true ⟨_,cx⟩ base odd ι ψ cap late
    exact arith k (by omega) 9 5 4 E (le_max_left ..) cx (planeConicFive_markedComplement E mask)
      ψ h l true (2*d) nt zero
  exact ⟨by simpa only [show (5:ℝ)-2+(2*2:ℕ)/2=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast] using
    estimate 2 (planeConicFive_nonoppositeRegularDimension E A out size h l),
    fun low ↦ by simpa only [show (5:ℝ)-2+(2*1:ℕ)/2=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] using estimate 1 low⟩

end DimensionGrowth
