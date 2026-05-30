"""上下文无关文法变换：消除ε产生式、单产生式、无用符号"""

import sys
from pathlib import Path


class CFG:
    """上下文无关文法"""

    def __init__(self, productions=None):
        self.productions = productions or {}
        self.start = None
        self.nonterminals = set()
        self.terminals = set()

    def analyze(self):
        """根据产生式分析终结符和非终结符"""
        self.nonterminals = set(self.productions.keys())
        self.terminals = set()
        for rhs_list in self.productions.values():
            for rhs in rhs_list:
                for ch in rhs:
                    if ch.isupper() and ch in self.nonterminals:
                        continue
                    if ch != 'ε':
                        self.terminals.add(ch)

    def copy(self):
        new = CFG()
        new.productions = {k: list(v) for k, v in self.productions.items()}
        new.start = self.start
        new.nonterminals = set(self.nonterminals)
        new.terminals = set(self.terminals)
        return new

    def __str__(self):
        lines = []
        for nt in sorted(self.productions.keys()):
            rhs = self.productions[nt]
            lines.append(f"{nt}→{'|'.join(rhs)}")
        return '\n'.join(lines)


def parse_grammar(text: str) -> CFG:
    """从文本解析文法，格式：A→α1|α2"""
    grammar = CFG()
    lines = [l.strip() for l in text.strip().splitlines() if l.strip() and not l.strip().startswith('#')]
    if not lines:
        raise ValueError("输入文件为空或无有效产生式")

    first = True
    for line in lines:
        if '→' in line:
            parts = line.split('→')
        elif '->' in line:
            parts = line.split('->')
        else:
            raise ValueError(f"无法解析产生式：{line}")

        if len(parts) != 2:
            raise ValueError(f"产生式格式错误：{line}")

        lhs = parts[0].strip()
        if not lhs:
            raise ValueError(f"产生式左部为空：{line}")

        rhs_str = parts[1].strip()
        rhs_list = [r.strip() for r in rhs_str.split('|') if r.strip()]
        if not rhs_list:
            raise ValueError(f"产生式右部为空：{line}")

        if first:
            grammar.start = lhs
            first = False

        grammar.productions.setdefault(lhs, [])
        for r in rhs_list:
            if r not in grammar.productions[lhs]:
                grammar.productions[lhs].append(r)

    grammar.analyze()
    return grammar


def eliminate_epsilon(cfg: CFG) -> CFG:
    """消除ε产生式"""
    result = cfg.copy()
    prods = result.productions

    nullable = set()
    changed = True
    while changed:
        changed = False
        for lhs, rhs_list in prods.items():
            if lhs in nullable:
                continue
            for rhs in rhs_list:
                if rhs == 'ε':
                    if lhs not in nullable:
                        nullable.add(lhs)
                        changed = True
                elif all(ch in nullable for ch in rhs):
                    if lhs not in nullable:
                        nullable.add(lhs)
                        changed = True

    print(f"  可空符号: {sorted(nullable)}")

    new_prods = {}
    for lhs, rhs_list in prods.items():
        new_rhs = []
        for rhs in rhs_list:
            if rhs == 'ε':
                continue

            nullable_pos = [i for i, ch in enumerate(rhs) if ch in nullable]
            if not nullable_pos:
                if rhs not in new_rhs:
                    new_rhs.append(rhs)
                continue

            n = len(nullable_pos)
            for mask in range(1, 2 ** n):
                chars = list(rhs)
                for j in range(n - 1, -1, -1):
                    if mask & (1 << j):
                        chars[nullable_pos[j]] = ''
                new_r = ''.join(chars)
                if new_r and new_r not in new_rhs:
                    new_rhs.append(new_r)

            if rhs not in new_rhs:
                new_rhs.append(rhs)

        if new_rhs:
            new_prods[lhs] = new_rhs

    if cfg.start in nullable:
        new_start = cfg.start + "'"
        while new_start in new_prods:
            new_start += "'"
        new_prods[new_start] = [cfg.start, 'ε']
        result.start = new_start

    result.productions = new_prods
    result.analyze()
    return result


def eliminate_unit(cfg: CFG) -> CFG:
    """消除单产生式（A→B 形式，B是非终结符）"""
    result = cfg.copy()
    prods = result.productions

    nonterminals = set(prods.keys())
    unit_pairs = {}
    for nt in nonterminals:
        unit_pairs[nt] = {nt}

    changed = True
    while changed:
        changed = False
        for lhs in nonterminals:
            for rhs in prods.get(lhs, []):
                if rhs in nonterminals:
                    old = unit_pairs[lhs]
                    new = old | unit_pairs.get(rhs, {rhs})
                    if new != old:
                        unit_pairs[lhs] = new
                        changed = True

    new_prods = {}
    for lhs in nonterminals:
        new_rhs = []
        for target in unit_pairs[lhs]:
            for rhs in prods.get(target, []):
                if rhs not in nonterminals and rhs not in new_rhs:
                    new_rhs.append(rhs)
        if new_rhs:
            new_prods[lhs] = new_rhs

    result.productions = new_prods
    result.analyze()
    return result


def eliminate_useless(cfg: CFG) -> CFG:
    """消除无用符号"""
    result = cfg.copy()
    prods = result.productions

    generating = set()
    changed = True
    while changed:
        changed = False
        for lhs, rhs_list in prods.items():
            if lhs in generating:
                continue
            for rhs in rhs_list:
                if all(ch in generating or ch in cfg.terminals for ch in rhs):
                    generating.add(lhs)
                    changed = True
                    break

    print(f"  生成符号: {sorted(generating)}")

    new_prods = {}
    for lhs, rhs_list in prods.items():
        if lhs not in generating:
            continue
        new_rhs = []
        for rhs in rhs_list:
            if all(ch in generating or ch in cfg.terminals for ch in rhs):
                new_rhs.append(rhs)
        if new_rhs:
            new_prods[lhs] = new_rhs

    reachable = set()
    if result.start in new_prods:
        stack = [result.start]
        while stack:
            nt = stack.pop()
            if nt in reachable:
                continue
            reachable.add(nt)
            for rhs in new_prods.get(nt, []):
                for ch in rhs:
                    if ch in new_prods and ch not in reachable:
                        stack.append(ch)

    print(f"  可达符号: {sorted(reachable)}")

    final_prods = {}
    for lhs, rhs_list in new_prods.items():
        if lhs not in reachable:
            continue
        new_rhs = []
        for rhs in rhs_list:
            if all(ch in reachable or ch in cfg.terminals for ch in rhs):
                new_rhs.append(rhs)
        if new_rhs:
            final_prods[lhs] = new_rhs

    result.productions = final_prods
    result.analyze()
    return result


def transform(cfg: CFG) -> CFG:
    """完整变换流程"""
    print("\n" + "=" * 50)
    print("原始文法:")
    print(cfg)

    print("\n[步骤1] 消除ε产生式")
    cfg = eliminate_epsilon(cfg)
    print(cfg)

    print("\n[步骤2] 消除单产生式")
    cfg = eliminate_unit(cfg)
    print(cfg)

    print("\n[步骤3] 消除无用符号")
    cfg = eliminate_useless(cfg)
    print(cfg)

    print("\n" + "=" * 50)
    print("最终文法:")
    print(cfg)
    return cfg


def main():
    input_file = Path(__file__).parent / "input.txt"
    if len(sys.argv) > 1:
        input_file = Path(sys.argv[1])

    if not input_file.exists():
        print(f"错误：输入文件不存在: {input_file}")
        sys.exit(1)

    try:
        text = input_file.read_text(encoding='utf-8')
        cfg = parse_grammar(text)
    except ValueError as e:
        print(f"解析错误: {e}")
        sys.exit(1)

    transform(cfg)


if __name__ == '__main__':
    main()
