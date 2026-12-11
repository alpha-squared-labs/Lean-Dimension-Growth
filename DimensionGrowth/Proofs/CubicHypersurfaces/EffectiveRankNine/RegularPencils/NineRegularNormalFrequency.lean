/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularProjectedTopRank
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularVaryingScalars
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreSupport
import TauCeti.RingTheory.FiniteType.PointSeparation

/-! Fourier support estimates on the actual three normal frequencies
at every geometric scalar pair, centre displacement and tangential frequency. -/
public noncomputable section
open Matrix MvPolynomial Module AlgebraicGeometry
open DimensionGrowth.EllipticArtinSchreier DimensionGrowth.BettiPhaseGraph DimensionGrowth.KummerSign
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k]
local notation "K" => Alg k

/-- Along each normal-frequency slice in the common family, the signed rank
in degree i is supported in codimension at least i-3. The retained open has
the original two deleted endpoints and its quadratic-character unit is one. -/
theorem normalFrequency_rankCodimension (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3)
    (hb : ∀ i,(B i).IsHomogeneous 2) (hc : c.IsHomogeneous 3)
    (σ ρ p : Alg k) (ns : σ≠0) (v : Vec K 6) (odd : ringChar k≠2) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (i : ℕ) (high : 3 ≤ i) :
    codimAtLeast {w : Vec K 3 | referenceEtale.rank (scalarFamily A B c) ψ
      (Fin.append ![σ,ρ,p] (Fin.append v w)) i≠0} (i-3) := by
  classical
  let η := algebraMap k (Alg k)
  let b (i : Fin 6) : Poly K 3 := rename Fin.succ (geometric (B i))
  let a := ρ*p
  let d := -((1-ρ)*p)
  let D := RegularTernaryCentre.maskPolynomial a d
  let R := Localization.Away D
  let : IsDomain R := Localization.Away.isDomain (RegularTernaryCentre.maskPolynomial_ne_zero a d)
  let coords (j : Fin 3) : R := algebraMap (Poly K 3) R (X j)
  let V := RegularTernaryCentre.phase (A.map η) b (geometric c) v σ a d
  let Z := scalarFamily A B c
  let z (w : Vec K 3) := Fin.append ![σ,ρ,p] (Fin.append v w)
  have domain (w t : Vec K 3) : t∈Z.domain (z w) ↔ t∈V.domain w := by
    refine (scalarValues A B c σ ρ p (Fin.append v w) t ns).1.trans ?_
    change _ ↔ t 0*(t 0-ρ*p)*(t 0- -((1-ρ)*p))≠0
    rw [sub_neg_eq_add]; rfl
  have val (w t : Vec K 3) (ht : t∈V.domain w) : Z.value (z w) t=V.value w t := by
    have vals := scalarValues A B c σ ρ p (Fin.append v w) t ns
    have eq := vals.2 (vals.1.mp ((domain w t).mpr ht))
    have pair : t ∘ Fin.succ=![t 1,t 2] := by funext j;fin_cases j <;> rfl
    have evalB (j : Fin 6) : eval t (b j)=eval₂Hom η ![t 1,t 2] (B j) :=
      (eval_rename _ _ _).trans (by rw [pair];exact MvPolynomial.eval_map ..)
    have l : back (m:=6) (Fin.append v w)=w := funext (Fin.append_right v w)
    have f : front (n:=3) (Fin.append v w)=v := funext (Fin.append_left v w)
    apply eq.trans
    change _=σ*eval t (geometric c)+dot w t-quad (A.map η) (fun j ↦ σ*eval t (b j)+v j)/(σ*t 0)
    rw [l,f]
    simp only [evalB,geometric,MvPolynomial.eval_map,MvPolynomial.coe_eval₂Hom,η]
  obtain ⟨r,_,_,_,legacy,_⟩ := RegularTernaryCentre.gaussChart_signedRankCodimension a d
    (A.map η) b (geometric c) v σ ns geometricCoefficientEmbedding ψ odd nt
  let f (w : Vec K 3) : R := r + ∑ j,algebraMap K R (w j)*coords j
  have two : IsUnit (2:R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k R)
  let et := (cover_finiteEtale (1:R) isUnit_one two).1
  have mem (g : R →ₐ[K] K) (w : Vec K 3) : g ∘ coords∈Z.domain (z w) :=
    (domain w _).mpr (legacy g w).1
  have compat (w : Vec K 3) : graph (Z.domain (z w)) (Z.value (z w)) (Z.unit (z w)) =
      RegularTernaryCentre.chartGraphPoints D ![f w,(1:R)] := by
    have read (g : R →ₐ[K] K) : g ∘ RegularTernaryCentre.chartGraphCoordinates D ![f w,(1:R)]=
        sectionPoint (Z.value (z w)) (Z.unit (z w)) (g ∘ coords) := by
      funext j
      cases j using Fin.addCases with
      | left j => simp [RegularTernaryCentre.chartGraphCoordinates,sectionPoint,coords,R]
      | right j =>
        fin_cases j
        · exact (legacy g w).2.1.trans (val w _ (legacy g w).1).symm
        · exact g.map_one
    ext y
    constructor
    · intro hy
      have source : front y ∈ Set.range (fun g : R →ₐ[K] K ↦ g ∘ coords) := by
        rw [RegularTernaryCentre.gaussChart_points a d]
        exact (domain w _).mp hy.1
      obtain ⟨g,eq⟩ := source
      exact ⟨g,(read g).trans ((congrArg (sectionPoint _ _) eq).trans (section_front _ _ _ hy))⟩
    · rintro ⟨g,rfl⟩
      change g ∘ RegularTernaryCentre.chartGraphCoordinates D ![f w,(1:R)] ∈ _
      rw [read]
      exact section_mem _ _ _ _ (mem g w)
  obtain ⟨point,_⟩ := TauCeti.exists_algHom_apply_ne_zero_of_ne_zero (k:=Alg k) («K»:=Alg k) (one_ne_zero (α:=R))
  choose C ranks using fun w ↦ RegularTernaryCentre.referenceRank_onRegularGraph D (f w) 1 Z
    (scalarFamily_bounded A B c hb hc) (z w) ⟨_,mem point w⟩ (compat w) et odd ψ
  change codimAtLeast {w | referenceEtale.rank Z ψ (z w) i≠0} (i-3)
  simp_rw [ranks]
  exact RegularTernaryCentre.principalOpen_signedRankCodimension D r 1 isUnit_one et geometricCoefficientEmbedding
    ψ odd nt C i high

end DimensionGrowth.NineRegular
