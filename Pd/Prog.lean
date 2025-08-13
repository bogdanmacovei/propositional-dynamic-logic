import Pd.Basic

namespace Pd

namespace rtc
inductive rtc {W : Sort u} (R : Rel W) : Rel W where
| refl (x : W) : rtc R x x
| tail {x y z : W} : R x y → rtc R y z → rtc R x z

theorem trans {x y z : W} (hxy : rtc R x y) (hyz : rtc R y z) : rtc R x z := by
  induction hxy with
  | refl x        => exact hyz
  | tail hxz hyy  ih => exact rtc.tail hxz (ih hyz)
end rtc

mutual
  inductive Form (Act : Type u) (PropVar : Type v) : Type (max u v) where
  | var  : PropVar → Form Act PropVar
  | bot  : Form Act PropVar
  | imp  : Form Act PropVar → Form Act PropVar → Form Act PropVar
  | box  : Prog Act PropVar → Form Act PropVar → Form Act PropVar

  inductive Prog (Act : Type u) (PropVar : Type v) : Type (max u v) where
  | atom  : Act → Prog Act PropVar
  | seq   : Prog Act PropVar → Prog Act PropVar → Prog Act PropVar
  | choice: Prog Act PropVar → Prog Act PropVar → Prog Act PropVar
  | star  : Prog Act PropVar → Prog Act PropVar
  | test  : Form Act PropVar → Prog Act PropVar
end

notation:40 "⊥" => Form.bot _ _
infixr:35 " → " => Form.imp _ _
notation:max "[" p "]" f => Form.box _ _ p f

section Semantics

variable {Act : Type u} {PropVar : Type v}
variable {W : Type u}


def Val := PropVar → Pred W

mutual
  def progDen (ρ : Act → Rel W) (I : Val (W:=W) (PropVar:=PropVar)) : Prog Act PropVar → Rel W
  | Prog.atom a => ρ a
  | Prog.seq π₁ π₂ => fun x z => ∃ y, progDen ρ I π₁ x y ∧ progDen ρ I π₂ y z
  | Prog.choice π₁ π₂ => fun x z => progDen ρ I π₁ x z ∨ progDen ρ I π₂ x z
  | Prog.star π       => rtc.rtc (progDen ρ I π)
  | Prog.test φ       => fun x y => x = y ∧ formDen ρ I φ x

  def formDen (ρ : Act → Rel W) (I : Val (W:=W) (PropVar:=PropVar)) :
      Form Act PropVar → Pred W
  | Form.var p      => I p
  | Form.bot        => fun _ => False
  | Form.imp φ ψ    => fun w => formDen ρ I φ w → formDen ρ I ψ w
  | Form.box π φ    => fun w => ∀ v, progDen ρ I π w v → formDen ρ I φ v
end


inductive Provable (Act : Type u) (PropVar : Type v) :
    Form Act PropVar → Prop where
| ax_imp1 (φ ψ : Form Act PropVar) :
    Provable Act PropVar (@Form.imp Act PropVar φ (@Form.imp Act PropVar ψ φ))
| ax_imp2 (φ ψ χ : Form Act PropVar) :
    Provable Act PropVar
      (@Form.imp Act PropVar
        (@Form.imp Act PropVar φ (@Form.imp Act PropVar ψ χ))
        (@Form.imp Act PropVar
          (@Form.imp Act PropVar φ ψ)
          (@Form.imp Act PropVar φ χ)))
| ax_K (π : Prog Act PropVar) (φ ψ : Form Act PropVar) :
    Provable Act PropVar
      (@Form.imp Act PropVar
        (@Form.box Act PropVar π (@Form.imp Act PropVar φ ψ))
        (@Form.imp Act PropVar
          (@Form.box Act PropVar π φ)
          (@Form.box Act PropVar π ψ)))
| ax_seq_to_nested (π σ : Prog Act PropVar) (φ : Form Act PropVar) :
    Provable Act PropVar
      (@Form.imp Act PropVar
        (@Form.box Act PropVar (Prog.seq π σ) φ)
        (@Form.box Act PropVar π (@Form.box Act PropVar σ φ)))
| ax_nested_to_seq (π σ : Prog Act PropVar) (φ : Form Act PropVar) :
    Provable Act PropVar
      (@Form.imp Act PropVar
        (@Form.box Act PropVar π (@Form.box Act PropVar σ φ))
        (@Form.box Act PropVar (Prog.seq π σ) φ))
| ax_choice_el (π σ : Prog Act PropVar) (φ : Form Act PropVar) :
    Provable Act PropVar
      (@Form.imp Act PropVar
        (@Form.box Act PropVar (Prog.choice π σ) φ)
        (@Form.box Act PropVar π φ))
| ax_choice_er (π σ : Prog Act PropVar) (φ : Form Act PropVar) :
    Provable Act PropVar
      (@Form.imp Act PropVar
        (@Form.box Act PropVar (Prog.choice π σ) φ)
        (@Form.box Act PropVar σ φ))
| ax_choice_intro (π σ : Prog Act PropVar) (φ : Form Act PropVar) :
    Provable Act PropVar
      (@Form.imp Act PropVar
        (@Form.box Act PropVar π φ)
        (@Form.imp Act PropVar
          (@Form.box Act PropVar σ φ)
          (@Form.box Act PropVar (Prog.choice π σ) φ)))
| ax_test_to_impl (ψ φ : Form Act PropVar) :
    Provable Act PropVar
      (@Form.imp Act PropVar
        (@Form.box Act PropVar (Prog.test ψ) φ)
        (@Form.imp Act PropVar ψ φ))
| ax_impl_to_test (ψ φ : Form Act PropVar) :
    Provable Act PropVar
      (@Form.imp Act PropVar
        (@Form.imp Act PropVar ψ φ)
        (@Form.box Act PropVar (Prog.test ψ) φ))
| ax_star_ind (π : Prog Act PropVar) (φ : Form Act PropVar) :
    Provable Act PropVar
      (@Form.imp Act PropVar
        (@Form.box Act PropVar (Prog.star π)
          (@Form.imp Act PropVar φ (@Form.box Act PropVar π φ)))
        (@Form.imp Act PropVar φ (@Form.box Act PropVar (Prog.star π) φ)))
| MP {φ ψ : Form Act PropVar} :
    Provable Act PropVar (@Form.imp Act PropVar φ ψ) →
    Provable Act PropVar φ →
    Provable Act PropVar ψ
| Nec (π : Prog Act PropVar) {φ : Form Act PropVar} :
    Provable Act PropVar φ →
    Provable Act PropVar (@Form.box Act PropVar π φ)
