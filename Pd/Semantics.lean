import Pd.Basic
import Pd.Prog

namespace Pd

namespace rtc
variable {W : Sort u} {R : Rel W}


theorem step {x y : W} (h : R x y) : rtc R x y :=
  rtc.tail h (rtc.refl _)


def Valid {Act : Type u} {PropVar : Type v} (φ : Form Act PropVar) : Prop :=
  ∀ {W : Type u} (ρ : Act → Rel W) (I : PropVar → Pred W) (w : W),
    formDen (W:=W) ρ I φ w

section Meta


theorem sound_star_induction
  {Act : Type u} {PropVar : Type v}
  (π : Prog Act PropVar) (φ : Form Act PropVar) :
  Valid (@Form.imp Act PropVar
          (@Form.box Act PropVar (Prog.star π) (@Form.imp Act PropVar φ (@Form.box Act PropVar π φ)))
          (@Form.imp Act PropVar φ (@Form.box Act PropVar (Prog.star π) φ))) := by
  intro W ρ I w h hφ
  let R : Rel W := progDen (W:=W) ρ I π

  have stepAll :
      ∀ {x : W}, rtc R w x →
                 formDen (W:=W) ρ I φ x →
                 formDen (W:=W) ρ I (@Form.box Act PropVar π φ) x := by
    intro x hx hxφ y hxy
    have hx' := h x (show rtc R w x from hx)
    exact hx' hxφ y (show R x y from hxy)
  have propagate_from :
      ∀ {x y : W},
        rtc R x y →
        rtc R w x →
        formDen (W:=W) ρ I φ x →
        formDen (W:=W) ρ I φ y := by
    intro x y hxy
    induction hxy with
    | @refl x =>
        intro _ hxφ; exact hxφ
    | @tail x y z hstep hrtc ih =>
        intro hxprefix hxφ
        have hbox_at_x : formDen (W:=W) ρ I (@Form.box Act PropVar π φ) x :=
          stepAll (x:=x) hxprefix hxφ
        have hφ_y : formDen (W:=W) ρ I φ y := hbox_at_x y hstep
        have hy_prefix : rtc R w y := trans hxprefix (rtc.step hstep)
        exact ih hy_prefix hφ_y

  intro v hv
  exact propagate_from hv (rtc.refl (R:=R) w) hφ
