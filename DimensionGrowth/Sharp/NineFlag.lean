/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NinePositiveFiniteField
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NinePositiveEffectiveRows
public import DimensionGrowth.Sharp.FlagBound
public import DimensionGrowth.Sharp.FlagProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NinePositiveFiniteField
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineNonsingularOutputCount
import Mathlib.Tactic

/-! Exact endpoint. Adapted from NinePositiveEffectiveRows. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpFlag

def WideTable : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),10≤n → ∀ A≥(1:ℝ),
    ∃ (Cₗ : ℝ) (b p : ℕ) (d B₀ : ℝ), ∀ B≥B₀,2≤B → ∀ (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)),
      PositiveFlagBox F H 9 B A → ¬ninePositiveGlobalCase (map (algebraMap (𝓞 K) K) F) →
      ∃ t : 𝓞 K,t≠0 ∧ ((Ideal.span {t}).absNorm:ℝ)≤B^d ∧ ∀ J∈primeDyad K (B^(6/5:ℝ)), t∉J →
        positiveFlagReductionAt F H p J → positiveFlagGeometryAt F H J → sectionVertexReductionAt F H J →
        positiveFlagLocalRowsAt F H J Cₗ b

theorem liftRows (rows : ninePositiveRowsIn 9) : ∀ n : ℕ, 10≤n → ninePositiveRowsIn n := by
  intro n _
  obtain ⟨C,b,p,onQuotient⟩ := rows
  obtain ⟨d,lift⟩ := fitsFifth_scalarPiece_surjectivePullback 9 n b
  let budget := max (n+b) d
  refine ⟨max 0 C,budget,max p 3,?_⟩
  intro k _ _ F H ψ char nontriv geo eff cod pos components noSpace alternative
  have three : 3 < ringChar k := (le_max_right ..).trans_lt char
  have high := three.trans_eq (Algebra.ringChar_eq k (Alg k))
  have nz (i : ℕ) (lo : 0 < i) (hi : i ≤ 3) : (i : Alg k)≠0 := fun zero ↦
    (hi.trans_lt high).not_ge (Nat.le_of_dvd lo ((ringChar.spec (Alg k) i).mp zero))
  let : NeZero (2:Alg k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:Alg k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  obtain ⟨G,L,J,split,eq,full,geoG⟩ := residueCubic_effectiveQuotient three geo eff
  have onto : Function.Surjective L := fun y ↦ ⟨J y,split y⟩
  let H₀ := H.map L
  obtain ⟨saturated,posG⟩ := positiveFlag_originalHyperplaneQuotient L onto eq geo.1 cod H pos
  change H=H₀.comap L at saturated
  have transfer := geometricPositiveFlag_surjectiveQuotient L onto eq geo.1 cod H₀
  have maxG := transfer.2.2.mp (saturated ▸ components)
  let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  have sur := geometricQuotient_surjective L onto
  change Function.Surjective P at sur
  have originalH : baseSpace H=(baseSpace H₀).comap P :=
    (congrArg baseSpace saturated).trans (baseSpace_quotientComap L onto H₀)
  have ground : geometric F=linearPullback P (geometric G) := eq ▸ linearPullback_baseChange _ L G
  have noPlane : ¬hasSingularLinearSpace (geometric G) 5 := fun h ↦
    noSpace (ground.symm ▸ nineSingularSpace_surjectivePullback P sur _ h)
  have residual : (∀ y : Vec (Alg k) 9,(hessian (geometric G) y).rank<9) ∨
      ¬hasOneBinaryOutput (geometric G) (baseSpace H₀) := by
    rcases alternative with deficient|denied
    · left
      intro y
      obtain ⟨x,rfl⟩ := sur y
      rw [←cubicHessian_rank_surjectivePullback P sur (G:=geometric G) (geoG.1.map _) x,←ground]
      exact deficient x
    · right
      intro h
      apply denied
      rw [ground,originalH]
      exact hasOneBinaryOutput_surjectivePullback P sur h
  obtain ⟨O,adm,table⟩ := onQuotient k G H₀ ψ ((le_max_left ..).trans_lt char) nontriv geoG full
    ((singularCodim_surjectiveQuotient_of_pullback L onto eq 3).mp cod) posG maxG noPlane residual
  obtain ⟨complex,V,marked,len,proper,mask,stable⟩ := admissibleOpen_quotientPreimage L adm sur
  refine ⟨P ⁻¹' O,⟨complex.enlarge (le_max_left ..),V,originalH ▸ marked,
    len.trans (le_max_left ..),proper,mask,stable⟩,?_⟩
  let S := {x : Vec k 9 | geomGrid O x}
  let E := {h : Vec k 9 | geomGrid (sectionVertex (geometric G) (baseSpace H₀)) h}
  let keep := fun (_ _ : Vec k 9) (a r : k) ↦ a*r*(a+r)≠0
  have bound := lift k L onto ψ nontriv G S E keep (max 0 C) (le_max_left ..)
    (table.monoConstant (le_max_right ..))
  have maskEq : {x : Vec k n | geomGrid (P ⁻¹' O) x}=L ⁻¹' S := by
    ext x
    change P (extendVec (algebraMap k (Alg k)) x)∈O ↔ extendVec (algebraMap k (Alg k)) (L x)∈O
    rw [show P (extendVec (algebraMap k (Alg k)) x)=_ from geometricQuotient_extendVec L x]
  have vertexEq (h : Vec k n) : geomGrid (sectionVertex (geometric F) (baseSpace H)) h ↔ L h∈E := by
    rw [saturated]
    exact geomGrid_sectionVertex_surjectiveQuotient L onto eq H₀ h
  have id : (fun z : Vec k (n+n) ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid (P ⁻¹' O) x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) =
      (fun z ↦ if L (front z)∈E then 0 else scalarPiece ψ (linearPullback L G) (L ⁻¹' S)
        (fun h x ↦ keep (L h) (L x)) (front z) (back z)) := by
    funext z
    rw [if_congr (vertexEq (front z)) rfl rfl,maskEq,eq]
  rw [id]
  exact bound.enlarge (le_max_right ..)

theorem certificates (rows : ninePositiveRowsIn 9) : WideTable := by
  intro K _ _ n lo A _
  obtain ⟨C,b,p,localRows⟩ := liftRows rows n lo
  obtain ⟨d,cert⟩ := ninePositive_residueExclusions K n lo A
  refine ⟨C,b,p,d,2,?_⟩
  intro B _ big F H data outside
  obtain ⟨t,nt,height,keep⟩ := cert B big F H data outside
  refine ⟨t,nt,height,?_⟩
  intro J _ good reduction geometry vertices
  unfold positiveFlagLocalRowsAt
  dsimp only
  intro k _ _ φ residue ψ nontriv
  obtain ⟨char,geo,flag,ground,_⟩ := reduction k φ residue
  obtain ⟨rank,cod,cmps⟩ := geometry k φ residue
  obtain ⟨_,sv,_,_⟩ := vertices k φ residue
  obtain ⟨linear,other⟩ := keep k φ (fun zero ↦ good (residue ▸ zero))
  rw [←ground] at flag other
  obtain ⟨O,openSet,estimate⟩ := localRows k (MvPolynomial.map φ F) (integralPlaneReduction H φ) ψ char nontriv geo
    (rank.trans data.rank) cod flag cmps linear other
  exact ⟨O,ground ▸ openSet,by rw [sv,←ground]; exact estimate⟩

theorem singleOutput (det : Claim.hessianFlagHeight)
    (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 10 ≤ n) :
    ∃ M ≥ (1:ℝ), sharp K n (fun F B ↦ effective F=9 ∧ singularCodim F 3 ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
      (∃ x, 9 ≤ (hessian (geometric F) x).rank) ∧ ∃ (H : Submodule K (Vec K n))
        (E S : Submodule (Alg K) (Vec (Alg K) n)),
        oneBinaryOutput (geometric F) E S (baseSpace H) ∧ finrank (Alg K) S+3=n) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨D,one,height⟩ := nineNonsingularOutput_originalHeight det K n hn 1 le_rfl
  obtain ⟨M,m,sectionCount⟩ := SharpPlane.smallProjective K n D (1/100) one (by norm_num) (by norm_num) (by omega)
  refine ⟨M,m,?_⟩
  obtain ⟨c,hc,count⟩ := sectionCount
  refine ⟨c,hc,?_⟩
  rintro F geo B big ⟨eff,cod,low,free,generic,H,E,S,output,width⟩
  have bo : 1 ≤ B := by linarith
  have short : shortFree F (1*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i w ↦ (hx.2.2 i w).trans (mul_le_mul_of_nonneg_right m (zero_le_one.trans bo))⟩
  obtain ⟨dim,budget⟩ := height F B H E S geo eff big short (by simpa only [one_mul] using low) generic output width
  have six : 6 ≤ finrank K (sectionVertexSpace F H) := by omega
  have exponent : (197/100:ℝ) ≤ (finrank K (sectionVertexSpace F H):ℝ)/3-1/100 := by
    have six' : (6:ℝ) ≤ finrank K (sectionVertexSpace F H) := by exact_mod_cast six
    linarith
  have normal : ¬singularCodim F 1 := by
    rintro ⟨i,hi,di⟩
    obtain ⟨j,hj,dj⟩ := cod
    have same : i=j := by exact_mod_cast hi.symm.trans hj
    omega
  apply count F geo B big
  exact ⟨normal,low,free,H,sectionVertexSpace F H,
    sectionVertex_invariant F H (by simpa only [baseSpace_finrank] using output.2.2.1),
    by omega,budget.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo exponent)
      (zero_le_one.trans one))⟩

end DimensionGrowth.SharpFlag
