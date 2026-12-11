/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputCoordinateBox
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannHeightCount
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputCoordinateBox
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.ThreeBinaryDirectionPairs

/-! In a projective height layer of the complete binary square, the
original hyperplane giving the input direction also has a Plücker height.
Separate the low original hyperplanes before estimating the conic targets. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates

/-- A power saving in the height of the output direction, uniform in
the binary projection, even when its two rows have unbounded height. -/
theorem squareSlope_sourceHeight (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ δ : ℝ,0<δ ∧ ∃ c>(0:ℝ),∀ (L : Vec K (m+3) →ₗ[K] Vec K 2),Function.Surjective L →
      ∀ (Q : Fin 3 → Poly K 2),(∀ i,(Q i).IsHomogeneous 2) → LinearIndependent K Q →
      ∀ (B J : ℝ),1≤J → J≤B →
      let H (x : Vec K (m+3)) (i : Fin 3) := eval (L x) (Q i)
      CardBound {x∈integralBox K (m+3) B | H x≠0 ∧ Height.mulHeight (H x)≤2*J}
        (c*B^(m+2)*J^(1-δ)) := by
  let δ := 1/(4*((m:ℝ)+4))
  have dpos : 0<δ := by dsimp [δ];positivity
  have den : 0<4*((m:ℝ)+4) := by positivity
  have smallδ : δ≤1/2 := by dsimp [δ];apply (div_le_iff₀ den).mpr;linarith [Nat.cast_nonneg (α:=ℝ) m]
  have expo : 2*δ*((m:ℝ)+4)=1/2 := by dsimp [δ];field_simp;ring
  obtain ⟨a,pa,spaces⟩ := ambientSubspaces_height_count K (m+3) (m+2) (by omega) 1 (by norm_num)
  obtain ⟨b,pb,box⟩ := linearBox K (m+3)
  obtain ⟨c,pc,conics⟩ := conicTargets publishedCounting_proved K dpos
  obtain ⟨d,pd,pack⟩ := subspaceBox_height_count K (m+3)
  refine ⟨δ,dpos,a*b+c*(2*d),by positivity,?_⟩
  intro L onto Q quad ind B J one small H
  let V (t : Vec K 2) (i : Fin 3) := eval t (Q i)
  let U (x : Vec K (m+3)) := (K ∙ L x).comap L
  have big := one.trans small
  have jp := zero_lt_one.trans_le one
  have bp := zero_lt_one.trans_le big
  let R := J^(2*δ)
  have rone : 1≤R := Real.one_le_rpow one (by positivity)
  have rb : R≤B := (Real.rpow_le_rpow_of_exponent_le one (show 2*δ≤1 by linarith)).trans (by simpa using small)
  obtain ⟨_,base,inject⟩ := binaryQuadricBasis_projective Q quad ind
  have dim (x : Vec K (m+3)) (nz : H x≠0) : finrank K (U x)=m+2 := by
    have nL : L x≠0 := fun h ↦ nz ((base _).mpr h)
    have ker := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at ker
    have h := quotientComap_finrank L onto (K ∙ L x)
    rw [finrank_span_singleton nL] at h
    change finrank K ↥((K ∙ L x).comap L)=m+2
    omega
  let S := {x∈integralBox K (m+3) B | H x≠0 ∧ Height.mulHeight (H x)≤2*J}
  let low := {x∈S | planeHeight (U x)≤R}
  let high := {x∈S | R<planeHeight (U x)}
  let I := {W : Submodule K (Vec K (m+3)) | finrank K W=m+2 ∧ planeHeight W≤R}
  have ls := cardBound_of_set_cover (spaces R rone) low
    (fun W : I ↦ {x∈integralBox K (m+3) B | x∈W.val})
    (fun x hx ↦ ⟨⟨U x,dim x hx.1.2.1,hx.2⟩,hx.1.1,Submodule.mem_span_singleton_self _⟩)
    (by positivity : 0≤b*B^(m+2)) (fun W ↦ box W.val (m+1) W.property.1 B big)
  have cost : R^(((m+3:ℕ):ℝ)+1)≤J^(1-δ) := by
    rw [show ((m+3:ℕ):ℝ)+1=(m:ℝ)+4 by push_cast;ring,show R=J^(2*δ) from rfl,← Real.rpow_mul jp.le,expo]
    exact Real.rpow_le_rpow_of_exponent_le one (by linarith)
  have lb := ls.weaken (show (a*R^(((m+3:ℕ):ℝ)+1))*(b*B^(m+2))≤(a*b)*B^(m+2)*J^(1-δ) by
    calc _ = (a*b)*B^(m+2)*R^(((m+3:ℕ):ℝ)+1) := by ring
         _ ≤ _ := by gcongr)
  obtain ⟨P,hom,irr,_,van⟩ := threeBinary_outputConic Q quad ind
  let T := atHeight (hypersurface P) (2*J)
  let Y (p : Point K 3) := {x∈high | ∃ u : K,u≠0 ∧ H x=u • p.rep}
  have each (p : T) : CardBound (Y p.val) ((2*d)*B^(m+2)/R) := by
    by_cases ne : (Y p.val).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp ne]; exact ⟨Set.finite_empty,by simp;positivity⟩
    obtain ⟨x,hx,u,nu,eq⟩ := ne
    have rk := dim x hx.1.2.1
    have bound := pack (U x) (m+1) rk 0 B big
    have hR : R≤planeHeight (U x) := hx.2.le
    have left : B^(m+1)≤B^(m+2)/R := (le_div_iff₀ (zero_lt_one.trans_le rone)).mpr
      ((mul_le_mul_of_nonneg_left rb (by positivity)).trans_eq (pow_succ ..).symm)
    have cap := (add_le_add left (div_le_div_of_nonneg_left (show 0≤B^(m+2) by positivity) (zero_lt_one.trans_le rone) hR))
    apply (bound.weaken ((mul_le_mul_of_nonneg_left cap (zero_le_one.trans pd)).trans_eq (show d*(B^(m+2)/R+B^(m+2)/R)=(2*d)*B^(m+2)/R by ring))).subset
    rintro y ⟨hy,v,nv,ey⟩
    have prop : V (L y)∈K ∙ V (L x) := Submodule.mem_span_singleton.mpr ⟨v/u,by
      change (v/u) • H x=H y
      rw [eq,ey,smul_smul,div_mul_cancel₀ _ nu]⟩
    exact ⟨by simpa only [translateSet,sub_zero,Set.mem_ofPred_eq] using (show y∈U x from inject _ _ prop),hy.1.1⟩
  have hs := cardBound_of_set_cover (conics P hom irr J one) high (fun p : T ↦ Y p.val)
    (by
      intro x hx
      let p := Projectivization.mk K (H x) hx.1.2.1
      obtain ⟨u,eq⟩ := Projectivization.exists_smul_eq_mk_rep K (H x) hx.1.2.1
      have pt : p∈T := by
        refine ⟨?_,(Projectivization.mulHeight_mk _).le.trans hx.1.2.2⟩
        change eval p.rep P=0
        rw [←show (u:K) • H x=p.rep from eq,hom.eval_smul,show eval (H x) P=0 from van _,mul_zero]
      exact ⟨⟨p,pt⟩,hx,(u:K)⁻¹,inv_ne_zero u.ne_zero,by
        rw [←show (u:K) • H x=p.rep from eq,inv_smul_smul₀ u.ne_zero]⟩)
    (by positivity : 0≤(2*d)*B^(m+2)/R) each
  have money : J^(1+δ)/R=J^(1-δ) := by
    rw [show R=J^(2*δ) from rfl,← Real.rpow_sub jp]
    congr 1
    ring
  have hb := hs.weaken (show (c*J^(1+δ))*((2*d)*B^(m+2)/R)≤c*(2*d)*B^(m+2)*J^(1-δ) by
    rw [←money];ring_nf; rfl)
  exact ((lb.union hb).weaken (by ring_nf; rfl)).subset fun x hx ↦
    (le_or_gt (planeHeight (U x)) R).imp (fun h ↦ ⟨hx,h⟩) (fun h ↦ ⟨hx,h⟩)

end DimensionGrowth.BinaryOutputCoordinates
