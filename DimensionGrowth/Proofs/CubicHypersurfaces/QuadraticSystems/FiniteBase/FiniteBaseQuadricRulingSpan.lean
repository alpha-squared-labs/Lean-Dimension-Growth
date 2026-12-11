/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseQuadricRulingProjection
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreAxisTopSpan
import all DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.TopPhaseLevelComponents
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointIncidenceFamily

/-! Recover the four independent directions on the actual double-endpoint
phase map from the scalar ruling. The computation permits both exceptional
values of λ and a nonzero quadratic on the two complementary variables. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.FiniteBaseQuadricRuling
variable {k : Type} [Field k] {M : NormalForms k 4 4}

structure RulingChart (M : NormalForms k 4 4) where
  A : Vec k 3 →ₗ[k] Vec k 4
  J : Vec k 2 →ₗ[k] Vec k 4
  normal_injective : Function.Injective A
  output_injective : Function.Injective J
  L : Poly k 2
  Q : Poly k 2
  linear : L.IsHomogeneous 1
  quad : Q.IsHomogeneous 2
  nonzero : Q≠0
  values : ∀ x,M.mapValue (A x)=J ![(x 0)^2,x 0*eval (Fin.tail x) L+eval (Fin.tail x) Q]

namespace RulingChart
variable (c : RulingChart M)

def displacement : Vec k 4 := c.A ![1,0,0]

private def blockMap {a b : ℕ} (P : Vec k a →ₗ[k] Vec k b) : Vec k (a+2) →ₗ[k] Vec k (b+2) :=
  (splitEndpointCoordinates k b 2).symm.toLinearMap.comp
    ((P.prodMap (LinearMap.id (R:=k) (M:=Vec k 2))).comp (splitEndpointCoordinates k a 2).toLinearMap)

private theorem blockFront {a b : ℕ} (P : Vec k a →ₗ[k] Vec k b) (w : Vec k (a+2)) :
    front (n:=2) (blockMap P w)=P (front (n:=2) w) := (funext fun _ ↦ Fin.append_left ..)

private theorem blockBack {a b : ℕ} (P : Vec k a →ₗ[k] Vec k b) (w : Vec k (a+2)) :
    back (m:=b) (blockMap P w)=back (m:=a) w := (funext fun _ ↦ Fin.append_right ..)

private def nextParameter (x : Vec k 3) : Vec k 3 := ![x 0+1,x 1,x 2]

private theorem step (x : Vec k 3) : c.A x+c.displacement=c.A (nextParameter x) := by
  rw [displacement,←map_add]
  apply congrArg c.A
  funext i
  fin_cases i <;> simp [nextParameter]

private theorem stepTail (x : Vec k 3) : Fin.tail (nextParameter x)=Fin.tail x := by funext i;fin_cases i <;> rfl

private theorem equations (μ Δ : k) (w : Vec k 5)
    (atEndpoint : blockMap c.A w∈twoEndpointFiber M c.displacement (c.J ![μ,Δ])) :
    ScalarSolutions c.L c.Q μ Δ w := by
  let x := normalProjection w
  have first : front (n:=2) (blockMap c.A w)=c.A x := (blockFront c.A w).trans (congrArg c.A (by funext i;fin_cases i <;> rfl))
  have a : back (m:=4) (blockMap c.A w) 0=w 3 := congrFun (blockBack c.A w) 0
  have r : back (m:=4) (blockMap c.A w) 1=w 4 := congrFun (blockBack c.A w) 1
  have eq := atEndpoint.2.2.2
  rw [first,c.step,c.values,c.values,stepTail,a,r] at eq
  have br := c.output_injective (show c.J (w 3 • ![(x 0)^2,x 0*eval (Fin.tail x) c.L+eval (Fin.tail x) c.Q]+
      w 4 • ![(x 0+1)^2,(x 0+1)*eval (Fin.tail x) c.L+eval (Fin.tail x) c.Q])=c.J (-![μ,Δ]) by
    rw [map_add,map_smul,map_smul,map_neg];exact eq)
  refine ⟨congrFun br 0,congrFun br 1,?_⟩
  rintro (zero|plus) vanish
  · apply atEndpoint.2.1
    rw [first,c.values]
    have z : x 0=0 := zero
    change eval (Fin.tail x) c.Q=0 at vanish
    simp only [z,vanish,zero_pow (by decide : 2≠0),zero_mul,zero_add]
    exact (congrArg c.J (show (![0,0]:Vec k 2)=0 by funext i;fin_cases i <;> rfl)).trans c.J.map_zero
  · apply atEndpoint.2.2.1
    rw [first,c.step,c.values,stepTail]
    have z : (nextParameter x) 0=0 := plus
    change eval (Fin.tail x) c.Q=0 at vanish
    simp only [z,vanish,zero_pow (by decide : 2≠0),zero_mul,zero_add]
    exact (congrArg c.J (show (![0,0]:Vec k 2)=0 by funext i;fin_cases i <;> rfl)).trans c.J.map_zero

/-- Every top component of the actual three-dimensional fibre has four
independent affine directions in the original Fourier variables (rH(t+p),t).
The nonzero endpoints supply the chart boundary conditions. -/
theorem topComponent_fourDirections [IsAlgClosed k] [NeZero (2:k)] (μ Δ : k) (diff : Δ≠0)
    (onRuling : ∀ z∈twoEndpointFiber M c.displacement (c.J ![μ,Δ]),front (n:=2) z∈c.A.range)
    (C : Set (Vec k (4+2))) (dim : affineDim (twoEndpointFiber M c.displacement (c.J ![μ,Δ]))=3)
    (top : topComponent (twoEndpointFiber M c.displacement (c.J ![μ,Δ])) C 3) :
    4≤finrank k (outputDirections (segreEndpointCoefficients M c.displacement) C) := by
  let T := twoEndpointFiber M c.displacement (c.J ![μ,Δ])
  let U := T∩C
  let B := blockMap c.A
  let S := B ⁻¹' U
  have dense := topIntersection_ideal (S:=T) dim top
  have hu : affineDim U=3 := by
    change ringKrullDim (Poly k (4+2) ⧸ vanishingIdeal k (T∩C))=_
    rw [dense];exact top.2.2.1
  obtain ⟨R,left⟩ := c.A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr c.normal_injective)
  have inverse (x) : R (c.A x)=x := LinearMap.congr_fun left x
  obtain ⟨P,pinv⟩ := c.J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr c.output_injective)
  have get (y) : P (c.J y)=y := LinearMap.congr_fun pinv y
  let X := blockMap R
  have restore (z) (hz : z∈U) : B (X z)=z := by
    obtain ⟨x,eq⟩ := onRuling z hz.1
    apply (splitEndpointCoordinates k 4 2).injective
    apply Prod.ext
    · change front (n:=2) (blockMap c.A (blockMap R z))=front z
      rw [blockFront,blockFront,←eq,inverse]
    · exact (blockBack c.A _).trans (blockBack R _)
  have high : 3≤affineDim S := hu ▸ linearImage_dimension_le S U X B
    (fun z hz ↦ show B (X z)∈U from by rw [restore z hz];exact hz) restore
  obtain ⟨d,size⟩ := twoEndpointFamily_complexity 4 4
  let z := Fin.append c.displacement (c.J ![μ,Δ])
  have zf : front (n:=4) z=c.displacement := (funext fun _ ↦ Fin.append_left ..)
  have zb : back (m:=4) z=c.J ![μ,Δ] := (funext fun _ ↦ Fin.append_right ..)
  have fibre : {w : Vec k 6 | Fin.append z w∈twoEndpointFamily M}=T := by
    ext w
    change back (Fin.append z w)∈twoEndpointFiber M (front (front (Fin.append z w))) (back (front (Fin.append z w))) ↔ _
    rw [show front (Fin.append z w)=z from (funext fun _ ↦ Fin.append_left ..),
      show back (Fin.append z w)=w from (funext fun _ ↦ Fin.append_right ..),zf,zb]
  obtain ⟨_,closed⟩ := zeroLocus_complexity (vanishingIdeal k C)
  have comp := complexity_linearPullback B (((fibre ▸ (size k M).fibre z)).inter (top.1 ▸ closed))
  have full := scalarSolutions_fourDirections c.L c.Q c.linear c.quad c.nonzero μ Δ diff S ⟨_,comp⟩
    (fun w hw ↦ c.equations μ Δ w hw.1) high
  let V := outputDirections (segreEndpointCoefficients M c.displacement) C
  let J := splitEndpointCoordinates k 4 4
  let normal := R.comp ((LinearMap.snd k _ _).comp J.toLinearMap)
  let out := P.comp ((LinearMap.fst k _ _).comp J.toLinearMap)
  let read : Vec k 8 →ₗ[k] Vec k 4 := LinearMap.pi ![(LinearMap.proj 0).comp normal,
    (LinearMap.proj 1).comp normal,(LinearMap.proj 2).comp normal,(LinearMap.proj 0).comp out]
  let features (x : Vec k 5) : Vec k 4 := ![x 0,x 1,x 2,x 4*(x 0+1)^2]
  have val (w : Vec k 5) : read (segreEndpointCoefficients M c.displacement (B w))=features w := by
    let x := front (n:=2) w
    let D := segreEndpointCoefficients M c.displacement (B w)
    have h : J D=((w 4) • M.mapValue (c.A (nextParameter x)),c.A x) := by
      change J (Fin.append _ _)=_
      let w₁ := back (m:=4) (B w) 1 • M.mapValue (front (n:=2) (B w)+c.displacement)
      let w₂ := front (n:=2) (B w)
      change J (J.symm (w₁,w₂))=_
      rw [J.apply_symm_apply]
      dsimp only [w₁,w₂]
      rw [show front (n:=2) (B w)=c.A x from blockFront _ _,c.step,
        show back (m:=4) (B w) 1=w 4 from congrFun (blockBack c.A w) 1]
    have hn : normal D=x := by change R (J D).2=x;rw [h,inverse]
    have ho : out D=w 4 • ![((nextParameter x) 0)^2,(nextParameter x) 0*eval (Fin.tail (nextParameter x)) c.L+eval (Fin.tail (nextParameter x)) c.Q] := by
      change P (J D).1=_
      rw [h,c.values,map_smul,get]
    funext i
    fin_cases i
    · exact congrFun hn 0
    · exact congrFun hn 1
    · exact congrFun hn 2
    · exact congrFun ho 0
  have below : outputDirections features S≤V.map read := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    refine ⟨_,Submodule.subset_span ⟨B x,hx.2,B y,hy.2,rfl⟩,?_⟩
    rw [map_sub,val,val]
  have bound := (Submodule.finrank_mono below).trans (Submodule.finrank_map_le read V)
  change outputDirections features S=⊤ at full
  rw [full,finrank_top,finrank_fin_fun] at bound
  exact bound

end RulingChart
end DimensionGrowth.FiniteBaseQuadricRuling
