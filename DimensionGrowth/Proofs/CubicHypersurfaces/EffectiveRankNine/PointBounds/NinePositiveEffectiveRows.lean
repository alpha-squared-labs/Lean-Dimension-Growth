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

/-! Passing to the effective cubic preserves the exclusions from the
number-field argument. A table in nine variables suffices even after
reintroducing either one or two true vertex coordinates. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- Pull back all three spaces of a single nonsingular binary output
through a surjection. The two quotient coordinates and the active
linear functional remain onto and nonzero on their respective spaces. -/
theorem hasOneBinaryOutput_surjectivePullback {k : Type} [Field k] {n m : ℕ}
    (L : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective L) {G : Poly k m} {H : Submodule k (Vec k m)}
    (out : hasOneBinaryOutput G H) : hasOneBinaryOutput (linearPullback L G) (H.comap L) := by
  let T (U : Submodule k (Vec k m)) : U.comap L →ₗ[k] U :=
    (L.comp (U.comap L).subtype).codRestrict U (fun x ↦ x.property)
  have sur (U) : Function.Surjective (T U) := by
    intro y
    obtain ⟨x,hx⟩ := onto y.val
    exact ⟨⟨x,show L x∈U from hx ▸ y.property⟩,Subtype.ext hx⟩
  have rank := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  obtain ⟨E,S,⟨es,sh,hH,B,u,Q,surB,nonzero,sym,det,kB,ku,identity⟩,hS⟩ := out
  have dimH := quotientComap_finrank L onto H
  have dimS := quotientComap_finrank L onto S
  refine ⟨E.comap L,S.comap L,⟨Submodule.comap_mono es,Submodule.comap_mono sh,by omega,
    B.comp (T H),u.comp (T S),Q,surB.comp (sur H),?_,sym,det,fun x ↦ kB (T H x),fun x ↦ ku (T S x),?_⟩,by omega⟩
  · intro zero
    apply nonzero
    ext y
    obtain ⟨x,rfl⟩ := sur S y
    exact DFunLike.congr_fun zero x
  · intro d x
    rw [polar_linearPullback,eval_linearPullback]
    exact identity (T S d) (T H x)

/-- A five-dimensional singular vector space on the nine-variable
quotient would lift to an original (n-4)-space in the singular cone. -/
theorem nineSingularSpace_surjectivePullback {k : Type} [Field k] {n : ℕ}
    (L : Vec k n →ₗ[k] Vec k 9) (onto : Function.Surjective L) (G : Poly k 9)
    (plane : hasSingularLinearSpace G 5) : hasSingularLinearSpace (linearPullback L G) (n-4) := by
  obtain ⟨U,dim,inc⟩ := plane
  have rk := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rk
  refine ⟨U.comap L,?_,?_⟩
  · have eq := quotientComap_finrank L onto U
    omega
  · rw [singularCone_surjectivePullback L onto]
    intro x hx
    exact inc hx

/-- Only the rank-nine table on the nine-variable residue cubic needs
to be supplied. All retained characteristic, quotient, endpoint and
frequency conditions lift to the original ten and eleven coordinates. -/
theorem ninePositiveFiniteFieldRows_of_effective (rows : ninePositiveRowsIn 9) : ninePositiveFiniteFieldRows := by
  intro n _ _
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

/-- All arithmetic input for the rank-nine local estimate has been
discharged once the nine-variable nonopposite table is given. -/
theorem ninePositiveRowCertificates_of_effective (rows : ninePositiveRowsIn 9) : ninePositiveRowCertificates :=
  ninePositiveRowCertificates_of_finiteField (ninePositiveFiniteFieldRows_of_effective rows)

end DimensionGrowth
