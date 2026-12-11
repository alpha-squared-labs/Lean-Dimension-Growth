/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicIsotropicPlane
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicAxialPolar
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeSingularExtension

/-! Identically flat silent slopes give a ground five-dimensional
singular linear space, hence also one for the original geometric cubic. -/
public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]

theorem nineRankThree_conicSingularSpace (large : 3≤Fintype.card k) (F : Poly k 9) (hom : F.IsHomogeneous 3)
    (L : Vec k 9 ≃ₗ[k] Vec k 9) (M : Mat k 6) (sym : M.IsSymm) (rk : M.rank=3)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (V : QuadricConicFrame M B)
    (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) (linearPullback L.symm.toLinearMap F)=quadricZeroCentreModel M B (fun p ↦ eval p c) x t)
    (marked : V.axis 0=0) (silent : quadricZeroCentreOutputs B V.axis=0) (cu : eval V.axis c=0)
    (J : Vec k 6 →ₗ[k] Vec k 6) (all : ∀ r,V.flatSlope c J r) : hasSingularLinearSpace (geometric F) 5 := by
  let u := V.axis
  have nu : u≠0 := by
    intro z
    have e := congrArg (fun x ↦ V.coordinates x 0) z
    simp [u,QuadricConicFrame.axis] at e
  let W := J.comp V.mixedMap
  let g := dotProductEquiv k (Fin 3) (gradientAt c u)
  let eq := quadricConic_allFlat V bh c ch marked silent cu J all
  have flat (t) : quad M (W t)=4*t 0*g t := (eq t).2
  obtain ⟨E,ed,prop⟩ := quadricConic_isotropicPlane M sym rk W g flat
  let e : Vec k 3 := ![1,0,0]
  let f := LinearMap.fst k E k
  let b := LinearMap.snd k E k
  let head := (E.subtype.comp f)-b.smulRight ((2:k)⁻¹ • W e)
  let tail := b.smulRight u
  let S := (splitEndpointCoordinates k 6 3).symm.toLinearMap.comp (head.prod tail)
  have read (x : E × k) : S x=Fin.append (x.1.val-(x.2/2) • W e) (x.2 • u) := by
    change Fin.append (x.1.val-x.2 • ((2:k)⁻¹ • W e)) (x.2 • u)=_
    rw [smul_smul,div_eq_mul_inv]
  have inj : Function.Injective S := (injective_iff_map_eq_zero S).mpr (fun x zero ↦ by
    have z := congrArg (splitEndpointCoordinates k 6 3) zero
    change (splitEndpointCoordinates k 6 3) ((splitEndpointCoordinates k 6 3).symm (head x,tail x))=_ at z
    rw [LinearEquiv.apply_symm_apply,map_zero] at z
    have tx : x.2 • u=0 := congrArg Prod.snd z
    have hx : x.1.val-x.2 • ((2:k)⁻¹ • W e)=0 := congrArg Prod.fst z
    have xb : x.2=0 := (smul_eq_zero.mp tx).resolve_right nu
    rw [xb,zero_smul,sub_zero] at hx
    exact Prod.ext (Subtype.ext hx) xb)
  let T := L.symm.toLinearMap.comp S
  have injectT : Function.Injective T := L.symm.injective.comp inj
  have width : finrank k T.range=5 := by
    rw [LinearMap.finrank_range_of_inj injectT,Module.finrank_prod,ed,Module.finrank_self]
  apply cubicGroundSingularSpace_geometric large F hom T.range width
  rintro y ⟨x,rfl⟩
  have sh := prop x.1.val x.1.property
  have pol (t : Vec k 3) := quadricConic_shearedPolar M sym W g flat e (by rfl) x.1.val sh.1 sh.2 x.2 t
  have sub : S x∈singularCone (linearPullback L.symm.toLinearMap F) := by
    rw [read]
    apply quadricConic_axialSingular _ (homogeneous_linearPullback _ hom) M sym B bh c ch model _ u marked silent cu x.2
    intro t
    change t 0*quad M _+x.2*(_ ⬝ᵥ V.mixedMap t)+x.2^2*g t=0
    rw [←(eq t).1]
    exact pol t
  rwa [singularCone_surjectivePullback L.symm.toLinearMap L.symm.surjective F] at sub

end DimensionGrowth
