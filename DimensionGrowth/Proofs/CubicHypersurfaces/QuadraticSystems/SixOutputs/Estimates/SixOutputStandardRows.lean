/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputStandardModel
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputStandardModel
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.ConjugateModels.SixOutputSplitCubicRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.ConjugateModels.SixOutputSplitCubicRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient

/-! Transfer of critical-plane amplitude and support bounds to the full
paired nonopposite scalar table, for an arbitrary cubic residual. -/
@[expose] public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth.SixOutputPureAxis
open SixOutputMixedFrame PureMixedLine
variable {k : Type} [Field k]

private def residualModel (Q : Poly k 4) (hQ : Q.IsHomogeneous 3) : NormalForms k 4 6 :=
  { model k with residual := Q, cubic := hQ }

/-- The two remaining bounds, in the twenty joined model coordinates. -/
def criticalControl [Fintype k] (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
    (ψ : AddChar k ℂ) (Y : Set (Vec (Alg k) 20)) (C : ℝ) : Prop :=
  ∀ (h l : Vec k 10) (V U : k),(e h).2 1=0 → normalCovector e l=plane V U →
    let G := scalarPiece ψ F {y | values (e y).2≠0} (fun _ x b r ↦ keep (e h).2 (e x).2 b r) h l
    let z := Fin.append (Fin.append (e h).2 (normalCovector e l)) (Fin.append (e h).1 (tangentCovector e l))
    ‖G‖≤C*residueSize k^7 ∧ (extendVec (algebraMap k (Alg k)) z∉Y → ‖G‖≤C*residueSize k^6*Real.sqrt (residueSize k))

private theorem exceptional_rows (A₀ : ℝ) (lower : 2≤A₀) (c : ℕ) :
    ∃ B,∀ (k : Type) [Field k] [Fintype k] (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
      (Q : Poly k 4) (hQ : Q.IsHomogeneous 3),
      (∀ a x,eval (e.symm (a,x)) F=dot a (values x)+eval x Q) → ∀ (ψ : AddChar k ℂ),ψ≠1 →
      ∀ Y : Set (Vec (Alg k) 20),complexity Y c → codimAtLeast Y 8 → criticalControl F e ψ Y A₀ →
      rows (fun d : Vec k (10+10) ↦ scalarPiece ψ F {y | (residualModel Q hQ).mapValue (e y).2≠0}
        (fun _ x b r ↦ exceptional (residualModel Q hQ) (LinearEquiv.refl k _) (direction k) (e (front d)).2 (e x).2 b r)
        (front d) (back d)) [(0,0),(6,3),(13/2,5),(7,8)] B A₀ := by
  obtain ⟨b,support⟩ := exceptional_plane_supports
  refine ⟨21+b+c,?_⟩
  intro k _ _ F e R₀ hR form ψ nt Y tc td boundsAt
  let M := residualModel R₀ hR
  let T := LinearEquiv.refl k (Vec k 4)
  let u := direction k
  let W := (planeMap k).range
  have planeProp (x : Vec k 4) (hx : binary (T.symm x)∈k ∙ u) : M.mapValue x∈W :=
    modelValues x ▸ (onPlane x).mpr ((ray x).mp hx)
  have rk : finrank k W≤2 := (LinearMap.finrank_range_le _).trans_eq (finrank_fin_fun ..)
  have orig : ∀ a x,eval (e.symm (a,x)) F=dot a (M.mapValue x)+eval x M.residual := by
    simpa only [show M.mapValue=values from funext modelValues,show M.residual=R₀ from rfl] using form
  have amp := exceptional_offPlane_bound_on M T (projection k) u u presentation kernel W planeProp F e orig ψ nt
  let K := Alg k
  let φ := algebraMap k K
  let E := planeFieldExtension K W
  obtain ⟨S,D,sc,sd,dc,dd,small,big⟩ := support K M.geometricModel E ((planeFieldExtension_finrank W).trans_le rk)
  let R := normalPair_twistFrame e
  let head := LinearMap.funLeft k k (Fin.castAdd 10 : Fin 10 → Fin (10+10))
  let L := head.comp R.toLinearMap
  let P := (L.toMatrix'.map φ).mulVecLin
  let J := (R.toLinearMap.toMatrix'.map φ).mulVecLin
  have onto := geometricQuotient_surjective L ((LinearMap.funLeft_surjective_of_injective k k _ (Fin.castAdd_injective 10 10)).comp R.surjective)
  have jonto := geometricQuotient_surjective R.toLinearMap R.surjective
  let U (r : ℝ × ℕ) : Set (Vec K 20) := if r.2=0 then Set.univ else if r.2=3 then P ⁻¹' S else
    if r.2=5 then P ⁻¹' D else J ⁻¹' Y
  refine ⟨U,?_,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · let chart : Chart K 20 := ⟨[],[]⟩
      have all : complexity (Set.univ : Set (Vec K 20)) 21 :=
        ⟨by decide,[chart],by simp,by simp [chart,Chart.bounded],by simp [chart,Chart.carrier]⟩
      exact ⟨all.enlarge (by omega),Or.inr ⟨by decide,by simp [U,affineDim_univ]⟩⟩
    · exact ⟨(complexity_linearPullback P sc).enlarge (by omega),codimAtLeast_surjectivePreimage P onto sd⟩
    · exact ⟨(complexity_linearPullback P dc).enlarge (by omega),codimAtLeast_surjectivePreimage P onto dd⟩
    · exact ⟨(complexity_linearPullback J tc).enlarge (by omega),codimAtLeast_surjectivePreimage J jonto td⟩
  intro z
  let h := front (n:=10) z
  let l := back (m:=10) z
  let p := (e h).2
  let v := normalCovector e l
  let G := scalarPiece ψ F {y | M.mapValue (e y).2≠0} (fun _ x b r ↦ exceptional M T u p (e x).2 b r) h l
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have proj : P (extendVec φ z)=Fin.append (extendVec φ p) (extendVec φ v) := by
    rw [show P (extendVec φ z)=_ from geometricQuotient_extendVec L z]
    have source : L z=Fin.append p v := by
      change head (normalPair_twistFrame e z)=_
      rw [normalPair_twistFrame_apply];exact funext (Fin.append_left _ _)
    rw [source];funext i;change Fin (4+6) at i
    cases i using Fin.addCases <;> simp [extendVec,φ,K,-Fin.natAdd_eq_addNat]
  have full : J (extendVec φ z)=extendVec φ (Fin.append (Fin.append p v) (Fin.append (e h).1 (tangentCovector e l))) := by
    rw [show J (extendVec φ z)=_ from geometricQuotient_extendVec R.toLinearMap z]
    exact congrArg (extendVec φ) (normalPair_twistFrame_apply e z)
  have output : M.geometricModel.mapValue (extendVec φ p)=extendVec φ (M.mapValue p) :=
    funext fun i ↦ (MvPolynomial.map_eval φ p (M.outputs i)).symm
  have into (w : Vec k 6) (hw : w∈W) : extendVec φ w∈E := by
    change w∈planeFieldPoints k (planeFieldExtension K W)
    rw [planeFieldPoints_extension];exact hw
  obtain ⟨van,cap⟩ := amp h l
  by_cases within : v∈W⊔(k ∙ M.mapValue p)
  swap
  · refine ⟨(0,0),by simp,by simp [U],?_⟩
    change ‖G‖≤A₀*q^(0:ℝ)
    rw [show G=0 from van within,norm_zero,Real.rpow_zero,mul_one]; linarith
  by_cases both : M.mapValue p∈W ∧ v∈W
  swap
  · refine ⟨(6,3),by simp,?_,?_⟩
    · change P (extendVec φ z)∈S
      rw [proj];apply small
      obtain ⟨w,hw,y,hy,eq⟩ := Submodule.mem_sup.mp within
      obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp hy
      have mapped : extendVec φ v=extendVec φ w+φ s • extendVec φ (M.mapValue p) := by
        rw [←eq,←hs];funext i;simp [extendVec]
      rw [output,mapped]
      exact Submodule.add_mem_sup (into _ hw) (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩)
    · change ‖G‖≤A₀*q^(6:ℝ)
      rw [Real.rpow_ofNat]
      exact (cap (not_and_or.mp both)).trans (mul_le_mul_of_nonneg_right lower (pow_nonneg qp.le _))
  obtain ⟨a,ha⟩ := both.2
  have vhit : v=plane (a 0) (a 1) := ha.symm
  have hy : p 1=0 := (onPlane p).mp (modelValues p ▸ both.1)
  have trace : G=scalarPiece ψ F {y | values (e y).2≠0} (fun _ x b r ↦ keep p (e x).2 b r) h l := by
    have ke : (fun (_ : Vec k 10) x b r ↦ exceptional M T u p (e x).2 b r) =
        (fun _ x b r ↦ keep p (e x).2 b r) := funext fun _ ↦ funext fun x ↦ funext fun b ↦ funext fun r ↦ propext (sameKeep ..)
    dsimp only [G];rw [ke,show M.mapValue=values from funext modelValues]
  have bounds := boundsAt h l (a 0) (a 1) hy vhit
  by_cases deep : J (extendVec φ z)∈Y
  · refine ⟨(7,8),by simp,deep,?_⟩
    change ‖G‖≤A₀*q^(7:ℝ)
    rw [trace,Real.rpow_ofNat]
    exact bounds.1
  · refine ⟨(13/2,5),by simp,?_,?_⟩
    · change P (extendVec φ z)∈D
      rw [proj];exact big _ _ (output ▸ into _ both.1) (into _ both.2)
    · rw [full] at deep
      change ‖G‖≤A₀*q^((13:ℝ)/2)
      rw [trace,show (13:ℝ)/2=6+1/2 by norm_num,Real.rpow_add qp,←Real.sqrt_eq_rpow,Real.rpow_ofNat]
      exact (bounds.2 deep).trans_eq (mul_assoc ..)

/-- Given the two critical-plane bounds and their codimension-eight support,
the complete table follows for any homogeneous cubic residual. -/
theorem standard_rows_of_critical (A₀ : ℝ) (lower : 2≤A₀) (c : ℕ) :
    ∃ (C : ℝ) (B : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 10),F.IsHomogeneous 3 → ∀ (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)),
      ∀ (Q : Poly k 4), Q.IsHomogeneous 3 → (∀ a x,eval (e.symm (a,x)) F=dot a (values x)+eval x Q) → 3<Fintype.card k →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠3 →
      ∀ Y : Set (Vec (Alg k) 20),complexity Y c → codimAtLeast Y 8 → criticalControl F e ψ Y A₀ →
        rows (fun z : Vec k (10+10) ↦ scalarPiece ψ F {y | values (e y).2≠0}
          (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z))
          ([(5,0),(6,2),(0,0),(6,3),(13/2,5),(7,8)] ++
            finiteSupportTable (RationalPlaneZeroCentre.splitCentreRow 6)) B C := by
  obtain ⟨C,b,pos,reg⟩ := regular_rows
  obtain ⟨a,exc⟩ := exceptional_rows A₀ lower c
  obtain ⟨d,base⟩ := RationalPlaneZeroCentre.split_zeroCentreRows 6 (by decide)
  refine ⟨C+A₀+2,b+a+d,by linarith,?_⟩
  intro k _ _ _ _ F hom e Q hQ form size ψ nt p3 Y tc td bound
  let M := residualModel Q hQ
  let T := LinearEquiv.refl k (Vec k 4)
  let A := projection k
  let u := direction k
  obtain ⟨j,ground⟩ := split_base_frame M T A u u presentation kernel
  have valuesEq : M.mapValue=values := funext modelValues
  have orig : ∀ a x,eval (e.symm (a,x)) F=dot a (M.mapValue x)+eval x M.residual := by
    simpa only [valuesEq,show M.residual=Q from rfl] using form
  have regularPart := reg k F e M T A u u presentation kernel orig ψ nt
  have exceptionalPart := exc k F e Q hQ form ψ nt Y tc td bound
  have zeroPart := base k F hom e j M orig ground ψ nt p3 size
  have nonzero := rows_add pos.le (by linarith : 0≤A₀) regularPart exceptionalPart
  obtain ⟨S,cert,cover⟩ := rows_add (by linarith : 0≤C+A₀) (by norm_num) nonzero zeroPart
  refine ⟨S,cert,fun z ↦ ?_⟩
  obtain ⟨r,hr,member,cap⟩ := cover z
  refine ⟨r,hr,member,?_⟩
  change ‖scalarPiece ψ F {y | values (e y).2≠0} _ (front z) (back z)‖≤_
  rw [←valuesEq]
  rw [split_centres F e M T u ψ (front z) (back z)]
  exact cap

end DimensionGrowth.SixOutputPureAxis
