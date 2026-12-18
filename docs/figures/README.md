# Figures

[The block diagram](blocks.svg) shows the star and the trees $H_4$ and $H_6$ before matching. The orange tips are ports, and the teal segments end in free sockets. [The drawing script](gadgets.py) uses ReportLab to produce the network, subdivision and single-tree figures.

Run the following commands from the repository root with librsvg and Python's ReportLab package installed. The output goes to `.lake/figures/`.

```sh
mkdir -p .lake/figures
SOURCE_DATE_EPOCH=0 rsvg-convert -f pdf1.5 docs/figures/blocks.svg -o .lake/figures/blocks.pdf
(cd .lake/figures && python3 ../../docs/figures/gadgets.py)
```

[Manuscript figures](../paper/figures/) · [Manuscript](../paper/main.pdf)
