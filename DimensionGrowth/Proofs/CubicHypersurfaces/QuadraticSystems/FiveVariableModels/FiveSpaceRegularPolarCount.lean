/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRegularPolarCuts
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTenLargeFibres
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.SmallSingularSpaceCount
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankTwo
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
import Mathlib.Algebra.MvPolynomial.Funext

/-! With a regular polar in the original singular five-space, a fixed
finite pencil cuts away every low-rank difference space of dimension
at least four, also for cubics with only eight effective variables. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

theorem singularFiveSpace_regularPolarBox (K : Type) [Field K] [NumberField K] (D ε : ℝ) (unit : 1≤D) (ep : 0<ε) :
    ∃ C>0,∀ (F : Poly K 10) (S : Submodule K (Vec K 10)) (B : ℝ),geoForm 3 F → effective F≤9 →
      ¬singularCodim F 1 → 2≤B → coeffHeight F≤B → shortFree F B → finrank K S=5 → (S:Set _)⊆singularCone F →
      planeHeight S≤D*B^(3/2:ℝ) → 2≤directionalRank F S → (∃ h∈S,3≤effective (polar F h)) →
      (∃ x : Vec (Alg K) 10,eval x (geometric F)=0 ∧ 8≤(hessian (geometric F) x).rank) →
      CardBound (zeroBox F B) (C*B^((10:ℝ)-2+ε)) := by
  classical
  obtain ⟨c,cp,classes⟩ := singularPolarClasses_of_rankBound K 10 5 (by decide) (3/2) D ε (by norm_num) unit ep
  obtain ⟨a,ap,cut⟩ := onCubicRankEight_lowHessianBox K 10
  obtain ⟨g,gp,polarCut⟩ := cubicQuadric_zeroBox K 10
  refine ⟨a+4*g+c,by positivity,?_⟩
  intro F S B geo eff normal two height free dim sing price rank high hit
  have bo : 1≤B := by linarith
  obtain ⟨E,card,proper,cover⟩ := fiveSpace_regularPolarCuts geo.1 S dim rank high
  let bad := {p∈zeroBox F B | ∃ q∈E,eval p q=0}
  let Z := {p∈zeroBox F B | 8≤(hessian F p).rank ∧ ∀ q∈E,eval p q≠0}
  have exceptional : CardBound bad (4*(g*B^((10:ℝ)-2))) := by
    apply cardBound_of_set_cover (I:=(E:Set (Poly K 10))) (a:=4)
      ⟨E.finite_toSet,by rw [Set.ncard_coe_finset];exact_mod_cast card⟩ bad (fun q ↦ {p∈zeroBox F B | eval p q.val=0})
    · rintro p ⟨hp,q,hq,z⟩;exact ⟨⟨q,hq⟩,hp,z⟩
    · positivity
    · exact fun q ↦ polarCut F _ B geo (proper _ q.property).1 (proper _ q.property).2 bo
  have box : Z⊆zeroBox F B := fun _ hp ↦ hp.1
  have properS : S ≠ ⊤ := fun eq ↦ by rw [eq,finrank_top,finrank_fin_fun] at dim;omega
  have count := classes F S B Z box geo normal two height free (by omega) sing (by convert price using 2; norm_num) (by
    intro p hp P low alt
    have sub : P≤S := Submodule.span_le.mpr (by
      rintro _ ⟨x,⟨_,eq⟩,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero S).mp ((map_sub S.mkQ x p).trans (sub_eq_zero.mpr eq)))
    have cap : finrank K P≤3 := by
      by_contra! big
      obtain ⟨h,hh,q,hq,b,nb,eq⟩ := cover P sub big low
      let V := (aeval (R:=K) p).toLinearMap.comp (Fintype.linearCombination K fun i ↦ pderiv i F)
      have on : P≤V.ker := Submodule.span_le.mpr (by
        rintro _ ⟨x,mem,rfl⟩
        have diff : x-p∈P := Submodule.subset_span ⟨x,mem,rfl⟩
        exact smallRadical_actualPolar geo.1 mem.1.1.2 hp.1.2 (sing (sub diff)))
      have z : eval p (polar F h)=0 := on hh
      rw [eq,smul_eq_C_mul,map_mul,eval_C] at z
      exact hp.2.2 q hq ((mul_eq_zero.mp z).resolve_left nb)
    exact ⟨by rw [show 2*(3/2:ℝ)=3 by norm_num];exact_mod_cast cap,fun _ ↦ lowPolarFibre_invariant geo.1 eff S properS sing Z
      (fun _ hz ↦ hz.1.2) p hp hp.2.1 low alt⟩)
  have grow := Real.rpow_le_rpow_of_exponent_le bo (le_add_of_nonneg_right (a:=(10:ℝ)-2) ep.le)
  have aBound := (cut F B geo hit two).weaken (mul_le_mul_of_nonneg_left grow ap.le)
  have gBound := exceptional.weaken (show 4*(g*B^((10:ℝ)-2))≤(4*g)*B^((10:ℝ)-2+ε) by rw [mul_assoc];gcongr)
  have all := ((aBound.union gBound).union count).subset (S:=zeroBox F B) (by
    intro p hp
    by_cases hi : 8≤(hessian F p).rank
    · by_cases on : ∃ q∈E,eval p q=0
      · exact Or.inl (Or.inr ⟨hp,on⟩)
      exact Or.inr ⟨hp,hi,fun q hq z ↦ on ⟨q,hq,z⟩⟩
    exact Or.inl (Or.inl ⟨hp,by omega⟩))
  norm_num only [Nat.cast_ofNat] at all
  rw [←add_mul,←add_mul] at all
  convert all using 2; norm_num

/-- A polar of rank at least three on the rational radical supplies a
projective estimate at the full five-space height B^(3/2). -/
theorem fourSingleLine_regularFiveSpace (K : Type) [Field K] [NumberField K] (D : ℝ) (unit : 1≤D) :
    ∃ M≥(1:ℝ),withEpsilon K 10 (fun F B ↦ singleLineFiniteModel 4 F ∧ coeffHeight F≤B ∧ shortFree F (M*B) ∧
      ∃ S : Submodule K (Vec K 10),finrank K S=5 ∧ kernelSpace F≤S ∧ (S:Set _)⊆singularCone F ∧
        planeHeight S≤D*B^(3/2:ℝ) ∧ ∃ h∈S,3≤effective (polar F h)) := by
  let I := LinearEquiv.refl K (Vec K 10)
  obtain ⟨R,ru,project⟩ := projectiveBoxInCoordinates I
  refine ⟨R,ru,fun ε ep ↦ ?_⟩
  obtain ⟨C,pos,count⟩ := singularFiveSpace_regularPolarBox K D ε unit ep
  have rp := zero_lt_one.trans_le ru
  refine ⟨C*R^((10:ℝ)-2+ε),mul_pos pos (Real.rpow_pos_of_pos rp _),?_⟩
  rintro F geo B two ⟨model,coeff,free,S,dim,inside,sing,height,high⟩
  have bp : 0<B := by linarith
  have grow : B≤R*B := le_mul_of_one_le_left bp.le ru
  obtain ⟨i,di,hi⟩ := singleLineSmallFibres_singularCodim (f:=4) model
  have normal : ¬singularCodim F 1 := by
    rintro ⟨j,dj,hj⟩;have eq : i=j := by exact_mod_cast di.symm.trans dj
    omega
  obtain ⟨N,form,_,finite,_⟩ := model
  have eff : effective F=8 := genericallyFiniteNormal_effective geo.1 N form finite
  have directions := smallRadical_polarRank F S inside
  have ker : effective F+finrank K (kernelSpace F)=10 := by
    rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq];exact (vertex_kernel_rank F).2
  have raw := count F S (R*B) geo (by omega) normal (two.trans grow) (coeff.trans grow) free dim sing
    (height.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow bp.le grow (by norm_num)) (zero_le_one.trans unit)))
    (by omega) high (N.genericallyFinite_sectionHessian (geo.1.map _) form finite 0)
  have points := project F geo.1 B (by linarith)
  rw [show linearPullback I.toLinearMap F = F from MvPolynomial.funext fun x ↦ eval_linearPullback _ x F] at points
  exact ⟨atHeight_finite _ _,(Nat.cast_le.mpr points).trans
    (raw.2.trans_eq (by rw [Real.mul_rpow rp.le bp.le,←mul_assoc];norm_num only [Nat.cast_ofNat]))⟩

end DimensionGrowth
